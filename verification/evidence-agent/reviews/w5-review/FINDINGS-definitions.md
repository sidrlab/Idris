## Рецензия W5, режим «определения». Ревизия `dedda0722bcada59dc97d821267559c029cc92bc`

**Вердикт: PASS.** BLOCKING- и NON-BLOCKING-замечаний нет. Есть 6 замечаний класса NOTE: что учесть при доказательствах и мутантах.

### Сверка с §12.2 (frozen A1-r5) по пунктам

Всё совпадает со спецификацией.

- **QB** (`ViewSpec.v:118–122`, `:137–139`):
  - поля идут в порядке спецификации: pid, txt, rev, obj, orig, aoff, len, page, vu, label, iso, inl;
  - в `QB_of` значения стоят на своих местах. Проверено на примере, где у aoff, len и vu разные значения (`ex_view`);
  - в QB нет полей ev, off, kid, ppid. Так и в спецификации.
- **TB** (`:123–127`, `:143–145`):
  - поля: pid, qref, tlang, segs, label, prov, mver, gl, vu, iso;
  - pid и qref не перепутаны: в примере это разные значения, p2 и p1;
  - label = `lab (tr_st tr)`. Полей rev, aoff, len, st, rid в TB нет, как в спецификации.
- **WB и XB** (`:131–132`): в WB поля `option PropId`, `option Kind`, `Reason`; в XB — `PropId`, `Kind`. Совпадает.
- **TLabel** (`:116`): `MachineUnreviewed | ReviewedBy (list ProtoId)`.
- **Group** (`:133`): ⟨head, tail⟩.
- **View** = `option Header × list Group`.
- **blk** (`:146–151`): ветвей три, на каждый конструктор `Decision`, значит функция тотальна. В WB идёт `Some (item_pid i)`, `Some (item_kind i)`, ω.
- **view**:
  - для `UnitW`: ⟨None, [⟨WB None None ω, []⟩]⟩;
  - для `UnitOk`: одна группа на каждый элемент с KQ или KX; в хвосте — все j из items с `j.κ = KT i.pid`.
  - Независимо проверено леммой `independent_view_literal`: `view U = view_lit U`. Здесь `view_lit` — дословное прочтение §12.2 через рекурсию по `flat_map`. Лемма закрыта.
- **flat** (`:171–172`): `concat` от `head :: tail`. Совпадает.
- **view_t** (`:176–182`):
  - QB или TB с `vu ≤ t_d` заменяются на `XB (item_pid i) (item_kind i)` своего элемента; WB остаются; форма групп не меняется.
  - Независимо подтверждено тремя леммами: `independent_view_t_pointwise` (Forall2 по группам и блокам с отношением замены), `independent_view_t_shape`, `independent_view_t_unitW`.
  - На примере (у Q vu = 50, у T vu = 30): при t_d = 29 вид совпадает с view; при t_d = 30 заменяется только TB; при t_d = 50 заменяются оба блока.
- **Независимость от алгоритмов.** ViewSpec транзитивно импортирует только Types, PolicyTypes, W2Types, BoundarySpec, ManifestSpec, TextSpec, InputSpec. Путей в `*Alg`, `*Refl`, `GateA*` нет. `Axiom`, `Admitted` и прочих запрещённых конструкций тоже нет.
- **Принятые исходники.** Относительно `formal/a2-w4-accepted` в `rocq/` изменились только `ViewSpec.v` (новый), `W5_STATUS.md` и `_CoqProject` (+1 строка).

### Два решения исполнителя

**TLabel — согласен.**
- `ProtoId` в Rocq есть: `PolicyTypes.v:12`. Посылка задания «типа нет» ошибочна, исполнитель прав.
- `ReviewedBy` включён так, как записан в §12.2.
- `lab` с одной ветвью тотальна на `TStA = {Unreviewed}`.

**inl — согласен.**
- `inline_safe_dec` построен на самом предикате §4.3 из BoundarySpec как sumbool. Значит, верен по построению, а `inl_of_spec` — честная эквивалентность.
- Тавтологии относительно алгоритма W1 нет.
- Совпадение с алгоритмом W1, которое исполнитель обещает, выводится. Я доказал его отдельно: `independent_inl_of_alg : inl_of x = inline_safeb x`, лемма закрыта.
- На граничных случаях §4.3 `inl_of` вычисляется верно: LF, PS, отрицательный префикс, незакрытый изолятор, вложенные изоляторы, LRE.

### Замечания (все NOTE)

| ID | Класс | Суть | Доказательство | Рекомендация |
|---|---|---|---|---|
| W5-D-01 | NOTE | Типы `QLabel` и `Iso` имеют по одному значению (`ViewSpec.v:114–115, 121, 126`). Поэтому части (f3) «QB.label = FoundFragment», «QB.iso = Block» и «TB.iso = Block» верны просто по типу. Нетривиальна только «TB.label = MachineUnreviewed». Это соответствует спецификации: в §12.2 эти поля зафиксированы через `:=`. | Рассуждение по определению типов | Не засчитывать эти части (f3) как мутанты: такую мутацию нельзя записать. В итоге этапа явно указать, что они верны по типу. |
| W5-D-02 | NOTE | Проекции `head` и `tail` записи Group (`:133`) перекрывают `List.head` и `List.tail` (а также `Env.tail` из micromega) во всех модулях, которые импортируют ViewSpec. | `Locate head` и `Locate tail` дают `Idris.ViewSpec.head` и `Idris.ViewSpec.tail`; списочные версии доступны только как `List.head` и `List.tail` | В модулях теорем писать `List.hd_error`, `tl` или полные имена. Имена спецификации не менять. |
| W5-D-03 | NOTE | Для (f0) достаточно, чтобы pid были без повторов (NoDup) и каждый KT ссылался на какую-нибудь голову. Требование, чтобы Q было раньше, не нужно. | `ex_late_ok`: T со ссылкой на более позднюю Q показан верно, перестановка есть. `ex_orphan_dropped`: T без головы теряется. `ex_dup_breaks_perm`: при повторе pid блок T показан дважды (4 блока при 3 элементах). | Мутант задания «(f0) без ссылок на более ранние KQ» записать как удаление всей посылки о ссылке (T-сирота). Если убрать только слово «ранние», формулировка останется верной, и мутант не будет опровергнут. Посылка «ранние» допустима как более сильная гипотеза, потому что её даёт `EarlierQ`. |
| W5-D-04 | NOTE | `view` и `view_t` строятся через общую функцию `view_with`, а мутант `blk_t` не может удалить блок. | Рассуждение | Мутант «`view_t` удаляет блок вместо XB» записывать изменением самой `view_t`, например фильтром блоков, а не через `blk_t`. |
| W5-D-05 | NOTE | Вычисления в унарной записи `nat` с кодами 82xx медленные. | `cbn` по `delta_sum [8297]` занял 64 с; `reflexivity` по `inl_of [8294;97;8297]` — 0,29 с; `vm_compute` — мгновенно | В ExamplesW5 для текстов с bidi-символами использовать `vm_compute`. |
| W5-D-06 | NOTE | Поправка к посылке задания о `ProtoId` (см. решение по TLabel выше). | `PolicyTypes.v:12` | Учесть при следующих заданиях. |

### Что запускал

- `rocq c --print-version` → 9.1.1, OCaml 5.4.1.
- `tools/build.sh` в папке этапа → «Build OK». Кэш уже был актуален, время 0,3 с.
- Чистая сборка вне репозитория: `git archive dedda07 verification/evidence-agent/rocq`, затем `rocq compile` всех 59 модулей из `_CoqProject` → код выхода 0, 2 мин 8 с. В ViewSpec только предупреждения abstract-large-number.
- `IndependentW5.v` поверх этой библиотеки → 7 из 7 `Print Assumptions` дают «Closed under the global context».
- `rocq check -silent Idris.IndependentW5 Idris.ViewSpec` → код выхода 0, около 39 с.
- Поиск запрещённых конструкций в ViewSpec, транзитивных импортов и diff относительно `formal/a2-w4-accepted` — результаты выше.

**Не запускал:** `reproduce.sh` и `reproduce-at.sh`. Это режим «определения», и `reviews/w5/reproduce.sh` на этой ревизии нет. Сценарий самопроверки по образцу `reproduce-independent.sh` из W4 не писал.

### Файлы рецензента

Не закоммичены, исходники кандидата не изменены:
- `/home/ali/projects/Idris/Idris-w5/verification/evidence-agent/reviews/w5-review/IndependentW5.v` — 7 закрытых результатов и примеры;
- `/home/ali/projects/Idris/Idris-w5/verification/evidence-agent/reviews/w5-review/VERIFICATION-definitions.log` — команды и фактические результаты.
