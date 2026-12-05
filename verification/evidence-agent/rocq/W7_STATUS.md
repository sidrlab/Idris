# W7 — NV_a и NV_sat

**Статус: принят 2026-12-05** ([DECISION §22](../../../docs/architecture-v0.2/DECISION.md)), тег `e0a-w7-accepted`. Рецензии — [FINDINGS-definitions](../reviews/w7-review/FINDINGS-definitions.md), [FINDINGS](../reviews/w7-review/FINDINGS.md).

## Задание

**База.** Ветка `formal/a2-e0a-w7` от коммита разрешения в `main`. Принятые исходники — теги `e0a-w0-accepted` … `e0a-w6-accepted`; материалы рецензий W6 — `reviews/w6-review/*` в `main` (добавлены после тега кандидата). Спецификация — `e0a-a1-r5-frozen`:
- §13.5: гипотезы NV-GB, NV-FR, NV-DEC, NV-SIG, набор 𝒲, NV_a, обоснование области, NV_sat и 𝒫₀;
- §2, «Область схемы E0a»: посылка ℓ_H ≥ 1 только для NV_a;
- §17.1: параметры и гипотезы;
- уточнения DECISION §10.1–10.2.

Объём — PROOF_PLAN §3, §6.1 и §6.3, строки W7; §6.2, последний пункт: NV_sat вместе с NV_a для конкретной 𝒫₀. Свидетели Env — [A1_ANALYSIS §4.5](../../../research/evidence-agent/A1_ANALYSIS.md#45-non-vacuity-свидетели). Это неформальный эскиз A1-r1/r2: данные свидетелей сверить с принятыми типами и errata и расхождения описать в итоге. Формулы §13.5 не менять.

**Цель, часть 1 — определения.** В Rocq их ещё нет. Записать дословно по §13.5:
- в новом Spec-модуле:
  - NV-GB (оба пункта, с `W ≠ []` и `valid W`), NV-FR, NV-DEC (три пункта), NV-SIG;
  - набор 𝒲: sk₁…sk₄, tp₀, gs₀. Скаляры: U+0628 = 1576, U+0062 = 98, U+0031 = 49;
- в `NonVacuityA.v` (имя из PROOF_PLAN §2), до доказательств:
  - 𝒫₀: gbw₀, dec_sk₀, dec_tp₀, parseT₀, kid₀, sig_ok₀;
  - формулировки NV_a(i)–(iv) и NV_sat как предложения (`Prop`).

**sig_ok и NV-SIG — решение владельца 2026-12-05.** `sig_ok` и `ReportCore` определены только в §14.1 (E0b, не заморожена). В `GateParams` их нет, и типы E0b в W7 не определяются. NV-SIG записать для произвольного типа ядра C: `∃ k, ∀ c : C, ∃ s, sig_ok k c s = true`, где `sig_ok : KeyId → C → Bytes → bool`. NV_sat: для всякого типа C существуют `p : GateParams` и такой `sig_ok`, что выполнены NV-GB, NV-FR и NV-DEC для p и NV-SIG для `sig_ok`. Свидетель `sig_ok₀(k, b, s) := (k = 0)` ядро не читает. Поэтому формула не слабее §13.5: в W9 подставляется C := ReportCore.

Решения, которые исполнитель обосновывает в итоге:
- **Схема и N_max.** В Rocq это поля `GateParams` (`W2Types.v:38`): `gp_scheme`, где ℓ_H — `hash_bytes` (`Types.v:47`), и `gp_nmax`. Посылки NV_a — `1 ≤ hash_bytes (gp_scheme p)` и `2 ≤ gp_nmax p`.
- **𝒫₀ как `GateParams`.** §13.5 не задаёт для 𝒫₀ схему и N_max. Выбрать `hash_bytes ≥ 1` и `gp_nmax ≥ 2`, чтобы к 𝒫₀ применялась NV_a. Байтовые строки ⟨k⟩ и ⟨0⟩ — одноэлементные `Bytes`.
- **Формы заключений.**
  - «gate_a содержит DQ q» в (ii)–(iv): в items есть элемент с решением `DQ q`.
  - «Запись e цитаты» в (iii): `e ∈ M.E` и `eid e = q.ev`; по K1 такая запись единственна.
  - sot(e) и eot(e) в вызове gbw — булевы `sotb`, `eotb` (`ManifestSpec.v:9–10`), как в `boundary_oracle` (`BoundarySpec.v:4`).
  - В (i) условие `τ.st = Unreviewed` в E0a верно по типу: у `TStA` один конструктор. Конъюнкт оставить.
- Spec-модуль не зависит от `*Alg`, `*Refl`, `GateA*`.

**Цель, часть 2 — теоремы.** Формулы брать дословно из §13.5. Не ослаблять, не добавлять посылок.
- **NV_a(i)–(iv)**: для всех p с ℓ_H ≥ 1, N_max ≥ 2, NV-GB и NV-DEC; для (iii) дополнительно NV-FR. Существуют Env и u:
  - (i) `gate_a p Env u = UnitOk h [⟨1, KQ, DQ q⟩; ⟨2, KT 1, DT τ⟩]` и `τ.st = Unreviewed`;
  - (ii) gate_a содержит `DQ q` с `q.page = Verified _ [g] _`;
  - (iii) gate_a содержит `DQ q` с `q.aoff ≠ q.off`, и для записи e цитаты `gbw(win e, sot e, eot e, |e.cl| + q.off) = None` и `e.base + q.off ∈ e.att`;
  - (iv) gate_a содержит `DQ q` с `q.page = Verified _ [g₁; g₂] _` и `g₁ ≠ g₂`.
- **NV_sat**: ∃ 𝒫. NV-GB ∧ NV-FR ∧ NV-DEC ∧ NV-SIG, в форме из решения по NV-SIG. Свидетель — 𝒫₀.
- **NV_a для 𝒫₀**: следствие NV_sat и NV_a — (i)–(iv) для конкретной 𝒫₀. Подстановка свидетелей вычисляется (`Example … := eq_refl` или `vm_compute`). Пример с 𝒫₀ универсальную NV_a не заменяет (§6.3).
- Историческую NV_b не механизировать (§14.6, КР-03). W0–W6, T1′, T4, T5, T7 и STAB ради посылки ℓ_H ≥ 1 не менять (§13.5).

**Контрольная точка — рецензия определений.** Записав и собрав часть 1, до доказательств, запустить рецензию в режиме «определения» по [REVIEW_PROMPT.md](../REVIEW_PROMPT.md). Список: NV-GB, NV-FR, NV-DEC, NV-SIG, 𝒲, 𝒫₀, формулировки NV_a(i)–(iv) и NV_sat, решения выше. Формулировки входят в эту рецензию: в W7 они и есть суть этапа, а ошибку в них дорого находить после доказательств. Ответ записать в `reviews/w7-review/FINDINGS-definitions.md`. BLOCKING-замечания исправить до доказательств.

**Из чего выводить.** Ниже предварительное соответствие. Ссылки на код проверены при подготовке задания. Цепочки — эскиз, исполнитель проверяет их в Rocq.

| Цель | Источник |
|---|---|
| Общий приём | 𝒫 абстрактна, поэтому `gate_a` (`GateA.v:184`) до конца не вычисляется. Байты sb, b_p, b_r взять из NV-DEC и переписать по ним `gp_dec_sk`, `gp_dec_tp`, `gp_parseT`. Ответы `gp_gbw` в точках `bstat` — по NV-GB и NV-FR. `gp_kid p M` произволен и входит только в h и q |
| G2–G6 (`preflight`, `GateA.v:175`) | `wf_K` — через `L3_5` (`ManifestRefl.v:383`) и WF_K вручную. K8: дайджестные поля свидетелей ≤ 40 < 2^(8·ℓ_H) при ℓ_H ≥ 1 (`bounded_digest`, `TextSpec.v:16`). K7: (a) и (b) пусты при `att = []`, (c) тривиальна для одной записи. `wf_unit` — `L7_1` (`InputRefl.v:68`) и `2 ≤ nmax` |
| (i) | A1_ANALYSIS §4.5 (i). Правила ρ_c, ρ_t, ρ_x, ρ_d с полем `rule_prv`. Без ρ_d запрос derived_display даёт Unknown, и T удерживается (A1-r2, M10, O-2). QS3: `bstat e 0` и `bstat e 1` — по NV-GB (`sotb` при j = 0, `eotb` при j = \|W\|). T — TS2–TS8 по свидетелю |
| (ii) | Свидетель (i), к нему Anchor a с `label = [49]` (Text, A1R-24), skeleton sk₂. `page_claim` (`GateA.v:26`) через `cover` даёт `Verified 40 [0] [1]` |
| (iii) | e₃: base 1, att [1], `rlen = Some 2`; skeleton sk₃. K7(b): `ask g e₃ 1 = None` по NV-FR, то есть не `Some false`. QS3: `bstat e₃ 0` — оракул даёт None, и `base + 0 ∈ att` (`bstat`, `BoundaryAlg.v:4`); `bstat e₃ 1` — по NV-GB. Итог: aoff = 1 ≠ off = 0 |
| (iv) | e₄; a₁ (page 0) и a₂ (page 1) с непересекающимися диапазонами; skeleton sk₄. PgCoh; итог `Verified 40 [0; 1] [1; 2]` |
| NV_sat | 𝒫₀ из §13.5; NV-SIG при k = 0 |

Если пункт не выводится, это блокер: зафиксировать его, формулу не ослаблять. Принятые леммы искать через `tools/lemma-index.sh | grep <слово>`.

**Результат:**
- новые модули в конце `_CoqProject`; принятые не меняются:
  - Spec-модуль части 1;
  - `NonVacuityA.v`: 𝒫₀, формулировки, свидетели, NV_a, NV_sat, NV_a для 𝒫₀;
  - `ExamplesW7.v`;
  - `AuditW7.v` с `Print Assumptions` для всех результатов;
- сценарий `reviews/w7/reproduce.sh` по образцу W6:
  - сверка blob: frozen; `.v` — на `e0a-w6-accepted`; `reviews/w6-review/*` — на базе W7;
  - регрессии прежних сценариев, включая `IndependentW6`;
  - guard независимости нового Spec-модуля;
  - мутанты и `rocq check`;
- итог внизу этого файла.

**Готово, когда:**
- доказаны NV_a(i)–(iv), NV_sat и NV_a для 𝒫₀; `Print Assumptions` выдаёт `Closed under the global context`;
- определения и формулировки записаны дословно, решения обоснованы, в рецензии определений нет BLOCKING;
- принятые исходники неизменны, `rocq check` проходит;
- формулировки без посылок области опровергнуты примерами в `ExamplesW7.v`:
  - (i) без `N_max ≥ 2`: при `gp_nmax = 1` и остальных посылках ни один вход не даёт двух элементов;
  - (iii) без NV-FR: при `gbw ≡ Some true` и остальных посылках заключение (iii) ложно;
  - (iv) без `ℓ_H ≥ 1`: при `hash_bytes = 0` ни один вход не даёт `Verified` с двумя различными страницами. Схема: по K8 у всех Anchor `aid = 0`, по K1 Anchor не больше одного (`ManifestSpec.v:16, 51, 57`), по T1′(g) (`TheoremsA.v:8`) каждая страница списка — от живого Anchor;
- мутанты в `GateA.v` отвергаются ошибкой внутри целевого доказательства. Пересобираются только `GateA` и целевой модуль. **Решение владельца 2026-12-05:** правило W3-I-04 и W5-R-02 (каждая мутированная формулировка опровергнута примером) в W7 обязательно только для первого мутанта. Для теоремы существования опровержение — отрицание пункта для всех Env и u, а это дорого. Формулировки NV_a закрепляет рецензия определений, область — опровержения выше. Для остальных мутантов достаточно отказа внутри доказательства. Минимум:
  - `preflight`: проверка N_max со сдвигом на единицу (`wf_unit … (pred (gp_nmax p)) …`) — NV_a(i). Опровержение: при `gp_nmax = 2` мутант совпадает с `gate_a` при `gp_nmax = 1` (копия, параметризованная функцией N_max, с леммой `_id` по `reflexivity`), а для неё (i) уже опровергнута выше;
  - QS3 (`GateA.v:55`): граница только по оракулу, `att` не учитывается — NV_a(iii);
  - `preflight` отвергает snapshot с непустым `att`. Так на выходе gate проявилась бы опечатка K7(a) «base ≤ p < base», о которой предупреждает §13.5 — NV_a(iii);
  - `page_claim`: `Verified f (firstn 1 ps) ids` — NV_a(iv);
  - `page_claim`: запрос страницы игнорируется, всегда `NoClaim` — NV_a(ii);
- примеры:
  - позитивные: каждый свидетель при 𝒫₀ вычисляется в точный выход, включая `Verified 40 [0] [1]`, `aoff = 1` и `Verified 40 [0; 1] [1; 2]`;
  - отрицательные: свидетель (i) без ρ_d — T удерживается (ожидается `permission_unknown`); свидетель (iv) при `hash_bytes = 0` — `UnitW invalid_snapshot`;
  - конфликтные: свидетель (iii) при `gbw(⟨ب⟩, false, true, 0) = Some false` — `UnitW invalid_snapshot` (K7(b): определённый ответ оракула важнее att); при `Some true` — DQ, но граница установлена оракулом, а не att;
- `tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w7/reproduce.sh` проходит на точном SHA кандидата, после чего ставится тег `e0a-w7-candidate`;
- итоговая рецензия по [REVIEW_PROMPT.md](../REVIEW_PROMPT.md) записана в `reviews/w7-review/FINDINGS.md`, BLOCKING-замечаний нет.

**Вне объёма:**
- E0b, NV_b и типы §14, в том числе ReportCore;
- Лемма ENC и кодек — W11;
- совокупный аудит и обязательства сценариев W8 (DECISION §15, §17, §19), в том числе регрессия `IndependentW6Final.v`;
- изменения frozen и принятых исходников.

**Известные замечания:**
- W4-R-02, W5-R-04 — поиск `Axiom` в сценарии, обязательство W8;
- W6-R-03 (отпечатки формулировок) и W6-R-05 (параметризация копий мутантов) — W8; новые копии W7 параметризовать сразу;
- W5-D-02: в модулях, импортирующих `ViewSpec`, проекции `head` и `tail` перекрывают `List.head` и `List.tail`;
- W3-I-01…05 — неблокирующие.

## Итог

**Кандидат** `2b549c32d711cdad83f9b09984fb609d51863401`, тег `e0a-w7-candidate`. После кандидата меняются только этот файл и материалы итоговой рецензии в `reviews/w7-review/` (`f654f14`).

**Модули** (в конце `_CoqProject`): `NonVacuitySpec.v` — NV-GB, NV-FR, 𝒲, NV-DEC, NV-SIG; `NonVacuityA.v` — 𝒫₀, формулировки, свидетели, NV_a(i)–(iv), NV_sat, `NV_a_P0`; `ExamplesW7.v`; `AuditW7.v` (57 результатов, все `Closed under the global context`). `NonVacuitySpec` зависит только от `Types`, `PolicyTypes`, `W2Types`, `TextSpec`. `NonVacuityA` достигает `GateA` только напрямую — без T4, `AdmissibleA` и модулей теорем (guard W7).

### Соответствие формулировок

- Гипотезы и 𝒲 записаны дословно по §13.5; NV-SIG — в форме решения владельца для произвольного типа C. Рецензия определений сверила их со второй записью в Rocq: PASS ([FINDINGS-definitions](../reviews/w7-review/FINDINGS-definitions.md)).
- `NV_a_i_holds … NV_a_iv_holds`: для всех p с `1 ≤ hash_bytes (gp_scheme p)`, NV-GB, NV-DEC и `2 ≤ gp_nmax p` (у (iii) ещё NV-FR) существуют Env и u с заключением §13.5 о самом `gate_a`. Других посылок нет.
- `NV_sat_holds`: для всякого C существуют p и `sig_ok` с NV-GB ∧ NV-FR ∧ NV-DEC ∧ NV-SIG; свидетель — 𝒫₀ и `sig_ok₀`.
- `NV_a_P0`: (i)–(iv) для 𝒫₀ — применение универсальных теорем к 𝒫₀ с леммами `P0_NV_GB`, `P0_NV_FR`, `P0_NV_DEC`, `P0_domain` (W7-D-01).
- Без посылок области формулировки ложны: `NV_a_i_without_nmax_refuted` (при N_max = 1 элементов не больше одного, через T4), `NV_a_iii_without_NV_FR_refuted` (gbw ≡ Some true), `NV_a_iv_without_width_refuted` (при ℓ_H = 0 — K8, K1 и T1′(g)).

### Решения из задания

- Схема и N_max — поля `GateParams`; посылки NV_a — `1 ≤ hash_bytes (gp_scheme p)` и `2 ≤ gp_nmax p`.
- 𝒫₀: ℓ_H = 1 и N_max = 2 — наименьшие значения области, рядом с опровержениями при ℓ_H = 0 и N_max = 1. ⟨k⟩ и ⟨0⟩ — одноэлементные `Bytes`.
- «gate_a содержит DQ q» — `HasQuote`: выход `UnitOk h items`, и в items есть элемент с решением `DQ q`.
- Запись e цитаты в (iii) — `∃ e ∈ M.E, eid e = q.ev`. Это не слабее спецификации: по K1 такая запись единственна (W7-D-02); рецензент вывел и форму «для каждой такой e» (W7-R-04).
- sot(e) и eot(e) в вызове gbw — `sotb`, `eotb`, как в `boundary_oracle`. Конъюнкт `τ.st = Unreviewed` сохранён.

### Отклонения и выборы

- Цепочки «Из чего выводить» были эскизом. В Rocq `wf_K`, `wf_unit` и остальные проверки вычисляются напрямую через `cbv` по этапам, а не через L3_5 и L7_1. Ширины переписываются леммой `dig_small` (ℓ_H ≥ 1), N_max раскладывается как `S (S k)`. Каждый ответ абстрактных `gbw`, декодеров и `parseT` переписывается по своей гипотезе до следующего этапа; K7(c) верна для любого ответа оракула. Полная нормализация с абстрактными декодерами не помещается в память, поэтому и нужны этапы.
- Свидетели A1_ANALYSIS §4.5 сверены с принятыми типами и errata: расхождений нет. Поля, не заданные в эскизе, выбраны так: basis Anchor ⟨0, None, 0⟩, label a₂ = ⟨U+0032⟩; в (iii) и (iv) H = ⟨Π⟩, O = ⟨⟩, payload пуст. Выходы при 𝒫₀ совпали с эскизом: vu = 100, `Verified 40 [0] [1]`, aoff = 1, `Verified 40 [0; 1] [1; 2]`.
- Мутант QS3 переводит на оракул обе границы цитаты. Мутант «всегда NoClaim» затеняет `preq` значением `None` в заголовке `page_claim`.
- Сверх задания сценарий:
  - сравнивает текст первого мутанта с копиями `preflight_nm` и `gate_nm` при nm = pred (в духе W6-R-05);
  - проверяет по `Check` в `AuditW7`, что теоремы имеют типы `NV_a_i` … `NV_sat`.

### Мутанты

Все пять отвергаются ошибкой внутри целевой теоремы `NonVacuityA`; пересобираются только `GateA` и `NonVacuityA`.

| Мутант | Цель | Опровержение |
|---|---|---|
| `wf_unit … (pred (gp_nmax p)) …` | `NV_a_i_holds` | `mutant_nmax_off_by_one_refuted` |
| QS3 только по оракулу | `NV_a_iii_holds` | — (DECISION §21) |
| `preflight` отвергает непустой `att` | `NV_a_iii_holds` | — |
| `Verified f (firstn 1 ps) ids` | `NV_a_iv_holds` | — |
| `page_claim` всегда `NoClaim` | `NV_a_ii_holds` | — |

### Проверки

- Локально: `tools/reproduce-at.sh 2b549c3… verification/evidence-agent/reviews/w7/reproduce.sh` — `W7 MACHINE PASS` за 941 с: сверка blob (frozen, 80 `.v` на `e0a-w6-accepted`, 135 файлов на базе W7, 4 файла рецензии определений), guards W3–W7, регрессии до `IndependentW7` (12/12), аудит W7 57/57, `rocq check` без аксиом, пять мутантов отвергнуты в целевых теоремах.
- CI: [run 47489743954](https://github.com/sidrlab/Idris/actions/runs/47489743954) по тегу `e0a-w7-candidate` на `2b549c3` — success, `W7 MACHINE PASS`.

### Рецензии

- Определения (`84628f8`): PASS ([FINDINGS-definitions](../reviews/w7-review/FINDINGS-definitions.md)). W7-D-01 учтено (`NV_a_P0`); W7-D-02 — действий не требуется; W7-D-03 — `ExamplesW7` и `AuditW7` не импортируют `ExamplesW6`.
- Итоговая (`2b549c3`): PASS WITH NON-BLOCKING REMARKS ([FINDINGS](../reviews/w7-review/FINDINGS.md)).
  - W7-R-01: итог дописан этим разделом. Исходники не менялись, повторного кандидата нет.
  - W7-R-02 и W7-R-03 — обязательства сценариев W8 по решению владельца ([DECISION §22](../../../docs/architecture-v0.2/DECISION.md)): регрессия `IndependentW7Final.v` и `IndependentW7FinalLink.v` с генерацией `GateAM*` и сверка отпечатков формулировок.
  - W7-R-04 — действий не требуется.
