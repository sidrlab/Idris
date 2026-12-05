# W6 — T7, STAB_a и завершение T1′(f)

**Статус: разрешён владельцем 2026-12-05** ([DECISION §18](../../../docs/architecture-v0.2/DECISION.md)). Исполнитель работает по этому заданию.

## Задание

**База.** Ветка `formal/a2-e0a-w6` от коммита разрешения в `formal/a2-w5-accepted`. Принятые исходники — теги `e0a-w0-accepted` … `e0a-w5-accepted`; материалы рецензий W5 — `reviews/w5-review/*` в ветке передачи (добавлены после тега кандидата). Спецификация — `e0a-a1-r5-frozen`: §12.1 (`hiQ`), §13.1(f) (третий пункт), §13.3(b), §13.4 (Лемма 13.4.1, T7, T7-view), §13.6 (STAB_a); уточнения DECISION §10.1–10.2; DECISION §15 (третий пункт T1′(f) целиком — в W6), §16 (полная T5(b) — после W6). Объём — PROOF_PLAN §3 и §6.1, строки W6.

**Цель, часть 1 — определения.** В Rocq их ещё нет. Это новая часть спецификации: её правильность сверяет рецензия. Записать дословно:
- §12.1: `hiQ` и поэлементная проекция `hi` вместе с типом результата (`HW ω | HOk⟨h, list⟩`, элемент ⟨pid, κ, Option Decision⟩). Для KQ и KX решение сохраняется, для KT стирается.
- §13.4: `shape(view U) := ⟨(pid головы, map pid хвоста) | группа⟩`.

Решения, которые исполнитель обосновывает в итоге:
- Имя `hi` в Rocq занято: `ManifestSpec.v:5`, верхняя граница записи. Выбрать другое имя.
- В W5 есть `T5View.shape`: список pid группы, голова :: хвост. Он лежит в модуле теорем, а не в Spec. Либо записать `shape` по §13.4 в Spec-модуле, либо обосновать, что `T5View.shape` ей равносилен и его можно использовать.
- Spec-модуль, как `ViewSpec`, не зависит от `*Alg`, `*Refl`, `GateA*`.

**Цель, часть 2 — теоремы.** Формулы брать дословно из §13.1, §13.3, §13.4, §13.6. Не переформулировать, не ослаблять, не добавлять посылок.
- **Лемма 13.4.1** (локальность Q): если `gate_a p e u = UnitOk h items`, `dec_sk(u.sb) = Some sk` и `sk.items[i] = SQ⟨id, ev, off, len, preq⟩`, то `items[i].d = admitQ p M Π c t id ev off len preq`.
- **T7**: для всех `p, M, Π, c, t, H₁, H₂, O₁, O₂, u₁, u₂` из `dec_sk(u₁.sb) = dec_sk(u₂.sb)` следует `hiQ(gate_a p ⟨M,Π,H₁,O₁,c,t⟩ u₁) = hiQ(gate_a p ⟨M,Π,H₂,O₂,c,t⟩ u₂)`.
  - Посылок валидности нет; случай UnitW входит.
  - Кванторы по O, H и payload обязательны: A1R-15, A1-F05.
- **T7-view** при тех же посылках:
  - головы групп `view(U₁)` и `view(U₂)` совпадают как блоки: те же QB и WB в том же порядке;
  - `shape(view U₁) = shape(view U₂)`.
- **STAB_a**: пусть `gate_a p ⟨M,Π,H,O,c,t⟩ u = UnitOk h items`, и `items[i].d` — `DQ q` или `DT τ` со сроком `vu`. Тогда для всех `t′` с `t ≤ t′ < vu`:
  - `gate_a p ⟨M,Π,H,O,c,t′⟩ u = UnitOk h′ items′`;
  - `h′` — это `h` со временем `t′`;
  - `items′[i] = items[i]`.

  Остальные входы фиксированы. Для DW теорема не утверждается. STAB_a не должна зависеть от полной T1′ (PROOF_PLAN §3), иначе будет цикл. Опираться на T4, `TheoremsA.T1'` из W4 и принятые леммы можно.
- **Завершение T1′(f).** Третий пункт §13.1(f): для всех `t′ ∈ [t, q.vu)`:
  - выполнено `Fresh(Π, t′)`;
  - выполнено `Permitted` того же запроса со временем `t′`;
  - решение Q не меняется (STAB_a для DQ).

  Для `Fresh` и `Permitted` взять лемму рецензента W4 `independent_f_interval` (`reviews/w4-review/IndependentW4.v:216`; DECISION §15). Доказательство перенести в новый модуль со ссылкой на источник; файл рецензии не менять. Итог — теорема полной T1′ в новом модуле: `TheoremsA.T1'` и третий пункт (f). Пункты (h) и (h′) — уже доказанные в W4 `T1'_h`, `T1'_h'`.
- **Полная T5(b)**: из `is_fact(items[i].d)` следует `items[i].d = DQ q` и полная T1′ для `q`.

**Контрольная точка — рецензия определений.** Записав определения части 1 и собрав их, до доказательств, запустить рецензию в режиме «определения» по [REVIEW_PROMPT.md](../REVIEW_PROMPT.md). Список: `hiQ`, поэлементная проекция и её тип, `shape`, решения по имени и по `shape`. Ответ записать в `reviews/w6-review/FINDINGS-definitions.md`. BLOCKING-замечания исправить до доказательств.

**Из чего выводить.** Ниже предварительное соответствие. Ссылки на код проверены по определениям при подготовке задания. Цепочки рассуждений взяты из схемы §13.6 и PROOF_PLAN; исполнитель проверяет их в Rocq.

| Цель | Источник |
|---|---|
| Л. 13.4.1 | `gate_a` (`GateA.v:184`). SQ планируется так: `plan_item` даёт `PlannedQ id (admitQ p m pi c t id ev off len preq)`, затем `release_item` даёт `mkItem id KQ d`. Решение не читает другие элементы, payload, O и H |
| T7, UnitW | G1 зависит только от `dec_sk(u.sb)`. `preflight` читает M, Π, c, t, sk, но не payload, O и H |
| T7, UnitOk | Заголовок `mkHeader (sk_uid sk) (gp_kid p m) (policy_id pi) c t` не зависит от payload, O и H. Пары (pid, kind) берутся из skeleton (`release_alignment`, W3). Q — по Л. 13.4.1; X — `DW unsupported_type`; решение T проекция стирает |
| T7-view | Головы `view` — blk элементов KQ и KX (`T5_f5`, W5). Хвосты строятся по kind KT в `view_with`, а не по решениям T |
| STAB_a, уровень единицы | `Fresh(Π, t′)`: `iss ≤ t ≤ t′` и `t′ < vu ≤ lease ≤ iss + ttl` (`future_min` ограничен `iss p + ttl p`, `PolicyAlg.v:61`). Другие проверки `preflight` время не читают |
| STAB_a, DQ | `L5_2` (`PolicyRefl.v:391`): на `[t, lease)` не меняются `eval` и `lease`. `L5_7`: `LeaseQOK ↔ v = leaseQ`. `leaseQ` — минимум `lease` и будущих `ChgK`, то есть отзывов записи и Anchor из множества `as` (`PolicySpec.v:40`). До `leaseQ` эти отзывы не наступают, а Anchor вне диапазона на cover не влияют. Отсюда совпадают страница, включая TextOnly, и `vu` |
| STAB_a, DT | Основа `q` совпадает: это DQ-случай, и `τ.vu ≤ q.vu` по AT8. `RecBind` требует `rec_top r ≤ t` (`PepSpec.v:7`), это сохраняется при `t′ ≥ t`. `RecPol` время не читает. `Permitted` и `LeaseOK` для rqT и rqD (AT7) сохраняет L5.2, потому что `τ.vu = min (min vT vD) q.vu` (AT8) |
| T1′(f), третий пункт | `independent_f_interval` (W4-R-01) для `Fresh` и `Permitted`; неизменность решения — STAB_a для DQ |
| T5(b) полная | `T5_b` (W5) и полная T1′ |

Если пункт не выводится, это блокер: зафиксировать его, формулу не ослаблять. Другие принятые леммы искать через `tools/lemma-index.sh | grep <слово>`.

**Результат:**
- новые модули в конце `_CoqProject`:
  - Spec-модуль определений части 1;
  - модули теорем. Принятые `TheoremsA.v` и `TheoremsT5.v` не меняются;
  - `ExamplesW6.v`;
  - `AuditW6.v` с `Print Assumptions` для всех результатов;
- сценарий `reviews/w6/reproduce.sh` по образцу W5:
  - сверка blob frozen и принятых W0–W5: `.v` — на `e0a-w5-accepted`, `reviews/w5-review/*` — на базе W6;
  - регрессии прежних сценариев, включая `IndependentW5` и `IndependentW5Final`;
  - guard независимости нового Spec-модуля;
  - guard: модуль STAB_a не достигает модуля полной T1′;
  - мутанты и `rocq check`;
- итог внизу этого файла.

**Готово, когда:**
- доказаны Лемма 13.4.1, T7, T7-view, STAB_a для DQ и DT, полная T1′ и полная T5(b); `Print Assumptions` выдаёт `Closed under the global context`;
- определения записаны дословно, решения по имени `hi` и по `shape` обоснованы;
- принятые исходники неизменны, `rocq check` проходит;
- мутанты отвергаются внутри целевых доказательств. Каждая мутированная формулировка опровергнута примером (W3-I-04); признак сценария опровержения не заменяет (W5-R-02). Минимум:
  - проекция не стирает решение T;
  - `gate_a` удерживает Q по содержимому ответа в O (A1-F05). Отдельно показать, что T7 при фиксированном O этот мутант пропускает;
  - решение Q зависит от payload;
  - хвост группы `view` зависит от решения T, а не от kind (T7-view);
  - `leaseQ` без отзывов Anchor из `as`; отдельно — без отзыва записи;
  - срок T без `vD`, то есть `min vT q.vu`;
  - STAB_a на замкнутом интервале `t ≤ t′ ≤ vu`;
  - решение Q зависит от соседнего элемента (Л. 13.4.1);
- примеры:
  - позитивный: два прогона `gate_a` с разными payload, O и H и разными решениями T при равных `hiQ`, равных головах и `shape`; STAB_a на прогоне с Q и T при нескольких `t′ < vu`;
  - отрицательный: при `t′ = vu` решение меняется — отзыв Anchor или записи, истечение правила;
  - конфликтный: DW при `t` становится DQ при более позднем `t′`, потому что правило вступает в силу позже; поэтому для удержанных элементов STAB_a не утверждается. TextOnly на интервале;
- `tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w6/reproduce.sh` проходит на точном SHA кандидата, после чего ставится тег `e0a-w6-candidate`;
- итоговая рецензия по [REVIEW_PROMPT.md](../REVIEW_PROMPT.md) записана в `reviews/w6-review/FINDINGS.md`, BLOCKING-замечаний нет.

**Вне объёма:**
- NV_a и NV_sat — W7;
- совокупный аудит и обязательства сценариев — W8 (DECISION §15, §17);
- независимость выбора источника, доступности и времени выдачи: T7 её не утверждает, это R1 и R2 (§13.4);
- E0b, Rust и любые изменения frozen.

**Известные замечания:**
- W4-R-01 — см. «Завершение T1′(f)»;
- W5-D-02: в модулях, импортирующих `ViewSpec`, проекции `head` и `tail` перекрывают `List.head` и `List.tail`;
- W5-R-04: ловить `Axiom` после `.` в той же строке желательно, но это обязательство W8, как и W5-R-01;
- W3-I-01…05 — неблокирующие.

## Итог

### Определения §12.1 и §13.4 (`HiQSpec.v`)

Записаны `HiItem` (поля `hi_pid`, `hi_kind`, `hi_dec : option Decision` в порядке ⟨pid, κ, Option Decision⟩), `HiUnit` с конструкторами `HW` и `HOk`, поэлементная проекция `hi_item`, `hiQ`, `pid_of` и `shape`. Ветви `hi_item`: KQ и `KX g` сохраняют решение (`Some d`), `KT qr` его стирает (`None`) и сохраняет `qr`. Модуль импортирует только `Types`, `PolicyTypes`, `W2Types`, `ViewSpec`; транзитивно — ещё `TextSpec`, `ManifestSpec`, `BoundarySpec`, `InputSpec`. Путей в `*Alg`, `*Refl`, `GateA*` нет (guard W6).

**Имя `hi` → `hi_item`.** Имя `hi` занято: `ManifestSpec.hi` — верхняя граница окна записи (Опр. 3.2). Модули теорем W6 загружают `ManifestSpec` через `GateA`, поэтому одноимённая проекция зависела бы от порядка импортов. Результат hi назван `HiItem`, результат hiQ — `HiUnit`; конструкторы `HW`, `HOk` — как в §12.1. В §12.1 `HOk ⟨h, list⟩`; в Rocq заголовок и список — два аргумента, как у принятого `UnitOk`.

**`shape` записан в Spec-модуле по §13.4.** `shape V := map (fun g => (pid_of (head g), map pid_of (tail g))) (snd V)` — пара «pid головы, pid хвоста», заголовок вида не входит. `pid_of` даёт поле pid блока §12.2: `Some` для QB, TB, XB и само поле `Option PropId` для WB; общий тип `Option PropId` нужен для головы WB⟨None,None,ω⟩ у UnitW. `T5View.shape` (W5) не взят: он лежит в модуле теорем и записан одним списком head :: tail. Равносильность доказана в `TheoremsW6.v`: `pid_of_block_pid` (`pid_of = T5View.block_pid`), `shape_T5View` (`T5View.shape V = map (fun x => fst x :: snd x) (shape V)`), `shape_iff_T5View` (равенства двух форм равносильны). Формулировка T7-view использует `HiQSpec.shape` с квалификацией (W6-D-01).

**Рецензия определений** (`e642574`): PASS, BLOCKING и NON-BLOCKING нет ([FINDINGS-definitions](../reviews/w6-review/FINDINGS-definitions.md)). Рецензент согласился с обоими решениями. Замечания NOTE:
- W6-D-01: в `T7_view` стоит `HiQSpec.shape`; `AuditW6` печатает `Locate shape` и `Check T7_view`, сценарий проверяет и то и другое;
- W6-D-02: мост к `T5View` — `pid_of_block_pid`, `shape_T5View`, `shape_iff_T5View`; доказательству T7-view леммы W5 не понадобились;
- W6-D-03: то, что решение несёт pid своего элемента, доказано прямо из `gate_a` (`gate_pids`, `admitQ_dec`, `admitT_dec`), без T4; так модуль T7 не зависит от `GateASound`, и мутанты `gate_a` отвергаются внутри T7;
- W6-D-04: мутант хвоста фильтрует хвост по DT, меняется список pid хвоста; головы сравниваются как блоки;
- W6-D-05: ссылка в комментарии исправлена на Опр. 3.2 (`5c54edf`), определения не менялись.

Регрессия рецензии `IndependentW6.v` (14 результатов) входит в сценарий W6.

### Кандидат

`cd3cf1f6b5bf9052c0952a4128ab459e6ebf6655`, тег `e0a-w6-candidate`. После кандидата меняются только этот файл и материалы итоговой рецензии в `reviews/w6-review/` (`b4142a0`).

### Модули

Новые модули в конце `_CoqProject`:

| Модуль | Содержание | Зависимости |
|---|---|---|
| `HiQSpec.v` | определения §12.1 и §13.4 | `Types`, `PolicyTypes`, `W2Types`, `ViewSpec` |
| `TheoremsT7.v` | `T7`, `L13_4_1`, `T7_view` | `GateA`, `HiQSpec`, `ViewSpec`, `InputSpec`; без T4, `AdmissibleA`, модулей теорем W4–W5 |
| `StabA.v` | `STAB_a`; части `STAB_a_Q` (решение Q), `STAB_a_T` (решение T) | `GateA`, `PolicyRefl` (L5.2, `future_min_sound`, `MinOK_unique`), `GenericRefl` (`sort_uniq_in`), `ManifestRefl`; без T4, `AdmissibleA`, `TheoremsA` и без `TheoremsW6` |
| `TheoremsW6.v` | `f_interval` (лемма W4-R-01), `T1'_full`, `T5_b_full_gate`, `T5_full`; мост `shape` ↔ `T5View.shape` | `TheoremsA` (W4), `TheoremsT5` (W5), `StabA` |
| `ExamplesW6.v` | примеры и опровержения мутированных формулировок | |
| `AuditW6.v` | `Print Assumptions` для каждого Lemma, Theorem, Example модулей W6 и для `hi_item`, `hiQ`, `pid_of`, `shape` | |

T7, Лемма 13.4.1 и STAB_a выведены из `gate_a` напрямую. T4 и `TheoremsA.T1'` для них не понадобились. Поэтому STAB_a не зависит ни от полной T1′, ни от T1′ W4, а мутант `gate_a` пересобирает только `GateA` и целевой модуль. Полная T1′ выведена из `TheoremsA.T1'`, перенесённой леммы W4-R-01 и STAB_a; обратного пути нет (guard W6).

### Соответствие спецификации

| Пункт | Формулировка в Rocq | Откуда |
|---|---|---|
| Л. 13.4.1 | `L13_4_1`: `gate_a p ⟨M,Π,H,O,c,t⟩ u = UnitOk h items`, `dec_sk(u.sb) = Some sk`, `sk.items[i] = SQ id ev off len preq` ⇒ items[i] существует и `items[i].d = admitQ p M Π c t id ev off len preq` | разбор `gate_a`: `plan_item` даёт `PlannedQ id (admitQ …)`, `release_item` — `mkItem id KQ d` |
| T7 | `T7`: для всех p, M, Π, c, t, H₁, H₂, O₁, O₂, u₁, u₂ из `dec_sk(u₁.sb) = dec_sk(u₂.sb)` следует `hiQ(gate_a p ⟨M,Π,H₁,O₁,c,t⟩ u₁) = hiQ(gate_a p ⟨M,Π,H₂,O₂,c,t⟩ u₂)`. Посылок валидности нет; UnitW входит | G1 и `preflight` не читают payload, O, H; заголовок и план строятся из sk; поэлементно `hi_item ∘ release_item` не читает решение T |
| T7-view | `T7_view`: при тех же посылках `map head (snd (view U₁)) = map head (snd (view U₂))` (головы как блоки, в порядке) и `HiQSpec.shape (view U₁) = HiQSpec.shape (view U₂)` | из T7: головы — `blk` элементов KQ и KX, их решения hiQ сохраняет; хвосты выбираются по kind `KT` (`refers_to`), pid блока = pid элемента (`gate_pids`) |
| STAB_a | `STAB_a`: `gate_a p ⟨M,Π,H,O,c,t⟩ u = UnitOk h items`, items[i] = it, `it.d = DQ q ∧ vu = q.vu` или `it.d = DT τ ∧ vu = τ.vu` ⇒ для всех t′ с `t ≤ t′ < vu` существуют h′, items′: `gate_a p ⟨M,Π,H,O,c,t′⟩ u = UnitOk h′ items′`, `h′ = mkHeader h.uid h.kid h.ppid h.c t′`, `items′[i] = items[i]`. Для DW не утверждается | уровень единицы: Fresh(Π, t′), так как iss ≤ t ≤ t′ и t′ < vu ≤ iss + Δ (`admitQ_out`, `admitT_out`, `lease_cap`), остальные проверки `preflight` время не читают; Q: `STAB_a_Q`; T: основа находится та же (`find_basis_stable` по `STAB_a_Q`, τ.vu ≤ q.vu) и `STAB_a_T` |
| STAB_a, DQ | `STAB_a_Q`: Fresh(Π, t), `admitQ … t … = DQ q`, `t ≤ t′ < q.vu` ⇒ `admitQ … t′ … = DQ q` | eval и lease запроса citation — L5.2 (`release_stable`); RevE записи и RevA Anchor из `as` до leaseQ не наступают (`revoked_later` по `chgk_times`); Anchor вне диапазона, не verified, другой ревизии или fac в `intersecting` не входят, отзыв в силе остаётся в силе (`intersecting_stable`); поэтому `cover`, страница (включая TextOnly), `used` и leaseQ совпадают (`future_min_shift`) |
| STAB_a, DT | `STAB_a_T`: Fresh(Π, t), `finishT … t … = DT τ`, `t ≤ t′ < τ.vu` ⇒ `finishT … t′ … = DT τ` | RecBind: top ≤ t ≤ t′ (`rec_match_later`); RecPol, ответ и сегменты не читают t; eval и lease для rqT и rqD — L5.2, так как τ.vu = min(min vT vD) q.vu ≤ vT, vD |
| T1′(f), третий пункт | `T1_f_interval`: для всех t′ с `t ≤ t′ < q.vu` — Fresh(Π, t′); Permitted для того же запроса citation `⟨c.subj, e.rev, citation, c.ter, c.pur, None, t′⟩`; `gate_a` при t′ — UnitOk с заголовком h при t′ и тем же items[i] | Fresh и Permitted — `f_interval` (лемма рецензента W4 `independent_f_interval`, перенесена без изменений; q.rev = e.rev по T1′(d)); неизменность решения — `STAB_a` для DQ |
| Полная T1′ | `T1'_full`: заключение `TheoremsA.T1'` ((a)–(g)), где рядом с `T1_f` стоит `T1_f_interval`. Полная T1′ §13.1 — это `T1'_full` вместе с `TheoremsA.T1'_h` и `TheoremsA.T1'_h'` (W4) для (h) и (h′) | `TheoremsA.T1'`, `f_interval`, `STAB_a` |
| Полная T5(b) | `T5_b_full_gate`: is_fact(items[i].d) ⇒ items[i].d = DQ q и `T1'_full_holds` для q; `T5_full`: полная (b) вместе с (c)–(f) из `TheoremsT5.T5` | `T1'_full` |

Предварительное соответствие из задания подтверждено, с уточнениями:
- Формулировки сильнее дословного текста там, где текст неявен: в Л. 13.4.1 доказано и существование items[i]; в STAB_a h′ задан полностью (h со временем t′), а не только «отличается временем»; в T1′(f) неизменность решения записана как неизменность всего items[i] и заголовка с t′.
- Цепочка «T: основа q совпадает» в задании опиралась на AT8; в Rocq она выведена из `gate_a`: первая строка QR с pid qr сохраняет решение по `STAB_a_Q`, так как τ.vu ≤ q.vu.
- `STAB_a_Q` и `STAB_a_T` несут посылку Fresh(Π, t). Это вспомогательные леммы; у `STAB_a` посылок, кроме перечисленных в §13.6, нет — Fresh(Π, t) следует из `gate_a … = UnitOk`.

### Примеры (`ExamplesW6.v`)

Данные — синтетика W2 (`ExamplesA`): Q с Verified, T, X; при t = 10 у Q vu = 28 (правило citation до 28), у T vu = 14 (derived_display до 14).
- **Позитивные.**
  - `t7_runs`, `t7_positive`, `t7_positive_by_theorem`: два прогона с одним skeleton и разными payload, O и H: в первом T получает DT, во втором `DW missing_payload`; hiQ равны вычислением и по `T7`.
  - `t7_view_positive`: головы и `shape` равны, `shape = [(Some qid, [Some tid]); (Some xid, [])]`.
  - `t7_unitw`: при несвежей Π обе стороны дают `HW stale_policy`.
  - `stab_positive`: при t′ = 11 и 13 решения Q и T прежние; при 14, 20 и 27 Q прежняя, а T после своего vu удержана; `stab_by_theorem_T`: STAB_a для T при t′ = 13.
- **Отрицательные** (при t′ = vu решение меняется).
  - `stab_boundary_rule_expiry`: при 28 Q — `permission_unknown`; при 14 T — `permission_unknown`.
  - `stab_boundary_anchor_revocation`: отзыв используемого Anchor в 20 даёт q.vu = 20; при 19 Q прежняя, при 20 — `unverified_page`.
  - `stab_boundary_entry_revocation`: отзыв записи в 22 даёт q.vu = 22; при 22 — `evidence_revoked`.
- **Конфликтные.**
  - `withheld_then_admitted`: правило citation вступает в силу в 15; при t = 10 Q удержана (`permission_unknown`), при 15 — DQ. `stab_for_withheld_refuted`: формулировка STAB_a, распространённая на DW (для всех t′ в пределах свежести Π), ложна.
  - `textonly_on_interval`: конфликтующий verified Anchor и fallback дают TextOnly с q.vu = 20 (отзыв конфликтующего Anchor); при 15 и 19 TextOnly сохраняется, при 20 — Verified.

### Мутанты

Каждый мутант отвергается ошибкой внутри целевого доказательства, и мутированная формулировка опровергнута примером из `ExamplesW6.v` (W3-I-04). Копия мутированного определения в примерах без мутации совпадает с оригиналом по `reflexivity` (`gate_rel_id`, `admitQ_lq_id`, `gate_lq_id`, `finishT_vu_id`, `gate_vu_id`).

| Мутант | Изменение | Цель | Опровержение |
|---|---|---|---|
| проекция не стирает решение T | `HiQSpec`: ветвь KT даёт `Some d` | `T7` | `mutant_projection_keeps_T_refuted` |
| `gate_a` удерживает Q по содержимому ответа в O (A1-F05) | `GateA.release_item`: Q → `permission_denied`, если в O есть непустой ответ | `T7` | `mutant_withhold_by_response_refuted`; T7 при фиксированном O мутанта пропускает: `T7_fixed_O_admits_withhold_by_response` |
| решение Q зависит от payload | `GateA.release_item`: Q → `malformed_payload` при непустом payload | `T7` | `mutant_quote_reads_payload_refuted` |
| решение Q зависит от соседнего элемента | `GateA.release_item`: Q удержана, если удержана первая Q единицы | `L13_4_1` | `mutant_quote_reads_neighbor_refuted`; T7 этот мутант пропускает: `T7_admits_quote_reading_neighbor` |
| хвост группы `view` зависит от решения T | `ViewSpec.view_with`: хвост — только элементы с DT | `T7_view` | `mutant_tail_by_decision_refuted` |
| leaseQ без отзывов Anchor из `as` | `GateA.admitQ`: срок — `future_min t (lease pi rq) (times_for (eid e) (rve pi))` | `STAB_a_Q` | `mutant_lease_without_anchor_revocation_refuted`, `…_gate_refuted` |
| leaseQ без отзыва записи | `GateA.admitQ`: срок — `future_min t (lease pi rq) (flat_map (fun a => times_for a (rva pi)) ids)` | `STAB_a_Q` | `mutant_lease_without_entry_revocation_refuted`, `…_gate_refuted` |
| срок T без vD | `GateA.finishT`: `min vT q.vu` | `STAB_a_T` | `mutant_trans_lease_without_display_refuted`, `…_gate_refuted` |
| STAB_a на замкнутом интервале | `StabA`: `t ≤ t′ ≤ vu` | `STAB_a` | `mutant_stab_closed_interval_refuted` |

### Проверки

Команда (локально, чистая копия точного SHA):

```bash
verification/evidence-agent/tools/reproduce-at.sh cd3cf1f6b5bf9052c0952a4128ab459e6ebf6655 \
  verification/evidence-agent/reviews/w6/reproduce.sh
```

Rocq 9.1.1, OCaml 5.4.1. Время 1007 с, код выхода 0, последняя строка `W6 MACHINE PASS (machine criteria only; semantic acceptance separate)`.

| Критерий | Результат |
|---|---|
| Frozen A1-r4 и A1-r5 | blob совпадают |
| Принятые `.v` на SHA W0, W1, W2, W3, W4, W5 | 18, 31, 49, 59, 64, 72 blob совпадают |
| Все `.v` и материалы рецензий на базе W6 (`8019897`), включая `reviews/w5-review/*` | 120 blob совпадают; префикс `_CoqProject` не изменён |
| Материалы рецензии определений W6 (`1955ce8`) | 4 blob совпадают |
| `Axiom`, `Parameter`, `Admitted`, `admit`, объявления вне секций, `Classical` и т. п. | нет |
| Guard W3, W4, W5 (без изменений) | пройдены |
| Guard W6: `HiQSpec` достигает только `ViewSpec` и Spec-модулей; `TheoremsT7` и `StabA` не достигают `TheoremsW6`, `GateASound` (T4), `AdmissibleA`, `T1Admissible`, `TheoremsA`, `T5View`, `T5Admissible`, `TheoremsT5`, примеров и аудитов | пройден |
| Сборка 70 модулей `_CoqProject` и регрессий IndependentW1R5, IndependentW2, RunAnchor, FinalCases, IndependentW3, IndependentW4, IndependentW5, IndependentW5Final, IndependentW6 | пройдена |
| Прежние аудиты и регрессии: Audit, AuditW1Boundary, AuditW1Policy, AuditW2, AuditW3, AuditW4, AuditW5; IndependentW1R5, IndependentW2, IndependentW3, IndependentW4, IndependentW5, IndependentW5Final, IndependentW6 | 20, 4, 11, 18, 78, 54, 73; 3, 4, 10, 11, 7, 11, 14 закрытых |
| `AuditW6`: все Lemma, Theorem, Example модулей W6 и `hi_item`, `hiQ`, `pid_of`, `shape`, включая `L13_4_1`, `T7`, `T7_view`, `STAB_a`, `STAB_a_Q`, `STAB_a_T`, `f_interval`, `T1'_full`, `T5_b_full_gate`, `T5_full` | 77/77 `Closed under the global context` |
| `T7_view` сформулирована через `HiQSpec.shape` (W6-D-01) | проверено по тексту и `Locate` |
| `rocq check -o`, 28 корневых модулей | PASS; `Axioms`, type-in-type, unsafe fixpoints, assumed positivity — `<none>` |
| Мутанты | 9/9 отвергнуты ошибкой внутри целевого доказательства, у каждого есть опровержение в аудите |
| После мутантов | исходники восстановлены, модули W6 пересобраны, 77/77, `rocq check` PASS |

**CI** тега `e0a-w6-candidate`: [run 47468040996](https://github.com/sidrlab/Idris/actions/runs/47468040996), `success` на `cd3cf1f`, образ Rocq 9.1.1; в журнале `W6 assumption audit: 77/77 closed`, 9 строк `Rejected mutant`, `W6 MACHINE PASS`.

Рецензент повторил прогон на том же SHA: код 0, 1090 с, `W6 MACHINE PASS` ([VERIFICATION.log](../reviews/w6-review/VERIFICATION.log)).

### Рецензии

- **Определения** (`e642574`): PASS, только NOTE W6-D-01…05; учтены, см. выше ([FINDINGS-definitions](../reviews/w6-review/FINDINGS-definitions.md)).
- **Итоговая** (`cd3cf1f`): PASS WITH NON-BLOCKING REMARKS, BLOCKING нет ([FINDINGS](../reviews/w6-review/FINDINGS.md)). Обе рецензии выполнены субагентом Opus с effort xhigh по шаблону `REVIEW_PROMPT.md`. Исходники после рецензии не менялись, повторного кандидата нет.
  - W6-R-01 (нет итога) — закрыто этим разделом.
  - W6-R-02 (квантор по H в T7 не охраняется мутантом сценария) — проверено и верно: все три мутанта T7 отвергаются и формулировкой с одним H. Сама T7 квантор по H₁, H₂ содержит, и `rv_T7` рецензента это закрепляет. Добавление мутанта H меняет исходники (сценарий, примеры) и требует `e0a-w6-candidate-2` с повторной рецензией — решение владельца, см. ниже.
  - W6-R-03, W6-R-05 (отпечатки формулировок, параметризация копий мутантов) — предложения для W8.
  - W6-R-04 (диапазон строк в комментарии `TheoremsW6.v:15`: верно `IndependentW4.v:171–240`) — проверено; исправить при следующем изменении исходников.
  - W6-R-06 — дополнительные мутанты рецензента отвергнуты, действий не требуется.

### Вопросы владельцу

1. W6-R-02: добавить мутант «Q удерживается при H ≠ []» с опровержением и регрессию `IndependentW6Final.v` в W6 (новый кандидат `e0a-w6-candidate-2` и повторная рецензия изменений) или записать в обязательства сценариев W8.
2. W6-R-03 и W6-R-05: включить ли в обязательства W8 сверку отпечатков формулировок и параметризацию копий мутантов.

### Ограничения

- T7 — невмешательство по значениям: независимость выбора источника, доступности и времени выдачи не утверждается (§13.4; R1, R2).
- STAB_a утверждается только для DQ и DT; для удержанных элементов она ложна (`stab_for_withheld_refuted`).
- Все результаты относятся к модели в Rocq, не к реализации. Примеры и мутанты — синтетика.
- NV_a, NV_sat — W7; совокупный аудит и обязательства сценариев (W4-R-02, W4-R-04, W5-R-01, W5-R-04) — W8.
