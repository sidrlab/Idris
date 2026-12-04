# W4 — T1′, целостность цитаты

**Статус: принят 2026-12-04** ([DECISION §15](../../../docs/architecture-v0.2/DECISION.md)), тег `e0a-w4-accepted`. Рецензия — [FINDINGS](../reviews/w4-review/FINDINGS.md).

## Задание

**База.** Ветка `formal/a2-e0a-w4` от коммита разрешения в `formal/a2-w3-accepted`. Принятые исходники — теги `e0a-w0-accepted` … `e0a-w3-accepted`. Спецификация — `e0a-a1-r5-frozen`, §13.1, с уточнениями DECISION §10.1–10.2. Объём — PROOF_PLAN §3 (строка W4) и §6.1 с изменениями §6.3.

**Цель.** Теорема T1′ для `U = gate_a p e u`. Для каждого элемента `⟨pid, κ, DQ q⟩` единицы `UnitOk` выполняются пункты A1-r5 §13.1:
- (a) запись `e` с `e.id = ev` единственна в `M.E` и не отозвана;
- (b) диапазон внутри записи и ревизии;
- (c) `q.txt = slice(e.txt, off, len)`, длина, `valid`;
- (d) привязка полей `q` и заголовка `h`;
- (e) границы графем на обоих концах и отсутствие `Some false` от оракула окна;
- (f) **частично:** `WF_K`, `Fresh` и `Permitted` в момент `t`, а также `t < q.vu`. Неизменность решения на `[t, q.vu)` закрывается после W6 через STAB_a;
- (g) страница: `NoClaim`, `Verified` или `TextOnly` с указанными условиями;
- (h) функциональность локатора при одном `M`; совпадение списков страниц при одних `Π`, `t` и `fac`;
- следствие (h′) между манифестами при K4 на объединении записей.

Формулы брать дословно из §13.1. Не переформулировать, не ослаблять, не добавлять посылок.

**Из чего выводить** (PROOF_PLAN §3). `T4 : forall p e u, Admissible_a p e u (gate_a p e u)` в `GateASound.v` даёт для `UnitOk` декодированный `sk`, `AdmUnit` (`WF_K`, `WF_Policy`, `Fresh`, `WF_c`, `WF_unit`), заголовок `h`, совпадение пар (pid, kind) и `AdmQ` для каждого DQ. `AdmQ` (`AdmissibleA.v`) ложно вне `SQ` и раскладывается на AQ1–AQ9. Предварительное соответствие, проверенное по определениям при подготовке задания:

| T1′ | Источник |
|---|---|
| κ = KQ, `sk.items[i] = SQ…` | совпадение пар (pid, kind) в `Admissible_a`; `AdmQ` для не-SQ ложно |
| (a) | AQ1 дословно |
| (b) | AQ2 и AQ7 (`q.aoff = base + off`), арифметика; граница `rlen` — K3 (`hi e ≤ L`, `hi = base + |txt| + |cr|`) |
| (c) | AQ3 → срез через `L2_2` (`TextRefl.v`); `valid(e.txt)` — K2 |
| (d) | AQ7 и равенство заголовка в `Admissible_a` дословно |
| (e) | AQ4; вторая часть — `L3_8` (`BoundaryRefl.v`) при `i = off` и `i = off + len` |
| (f), часть W4 | `WF_K`, `Fresh` — `AdmUnit`; `Permitted` — AQ6; `t < q.vu` — из AQ9 (`LeaseQOK` → `MinOK`) и `Fresh`, нужна небольшая лемма |
| (g) | AQ8 (`PageOK`): три случая дают обе стороны эквивалентности для `NoClaim` |
| (h), (h′) | (c) и (d) плюс K4 через `L3_2` (`ManifestRefl.v`); списки страниц — `L3_3` (`PageRefl.v`) |

Соответствие предварительное: исполнитель подтверждает его в Rocq. Если пункт не выводится, это блокер — зафиксировать, а не ослаблять формулу. Другие принятые леммы искать через `tools/lemma-index.sh | grep <слово>`.

**Результат:**
- новый модуль с T1′ в конце `_CoqProject` (PROOF_PLAN §2 предлагает имя `TheoremsA.v`);
- `AuditW4.v` с `Print Assumptions` для T1′ и вспомогательных лемм;
- сценарий `reviews/w4/reproduce.sh` по образцу W3: сверка blob frozen и принятых исходников, регрессии рецензий W1–W3, мутанты, `rocq check`;
- итог внизу этого файла.

**Готово, когда:**
- доказаны (a)–(e), (g), (h), (h′) и указанная часть (f); `Print Assumptions` выдаёт `Closed under the global context`;
- принятые исходники неизменны, `rocq check` проходит;
- мутанты ключевых пунктов отвергаются внутри целевых доказательств;
- есть позитивный, отрицательный и конфликтный примеры, включая `TextOnly` и страничный конфликт;
- `tools/reproduce-at.sh <SHA> verification/evidence-agent/reviews/w4/reproduce.sh` проходит на точном SHA кандидата, после чего ставится тег `e0a-w4-candidate`.

**Вне объёма:** окончательная (f) — W6; T5, T7, STAB_a, NV — W5–W7; E0b, Rust и любые изменения frozen.

**Известные замечания.** W3-I-01…05 в `reviews/w3-independent/FINDINGS.md` неблокирующие. W3-I-03 (сценарий читает рабочую папку) снимается запуском через `tools/reproduce-at.sh`.

## Итог

**Роль:** исполнитель W4. **База:** `2e9dfa61ad4d6774549aaae313ae1762ff70ba3d` (разрешение W4, DECISION §13). **Кандидат:** `0652fdb6a5b1f6a56be6b77f13688a81a0237d61`, ветка `formal/a2-e0a-w4`. Тег `e0a-w4-candidate` указывает на этот SHA.

### Что доказано

Новые модули в конце `_CoqProject`: `T1Admissible.v`, `TheoremsA.v`, `ExamplesW4.v`, `AuditW4.v`; сценарий [reviews/w4/reproduce.sh](../reviews/w4/reproduce.sh). Принятые исходники и frozen не менялись.

- `T1'` (`TheoremsA.v:8`): для `gate_a p env u = UnitOk h items` и `items[i] = ⟨id, k, DQ q⟩` — `k = KQ`, существуют `sk` с `dec_sk(u.sb) = Some sk`, `sk.items[i] = SQ⟨id, ev, off, len, preq⟩` и `e ∈ M.E`, для которых выполнены пункты (a)–(e), (g) и W4-часть (f). Пункты записаны определениями `T1_a … T1_g` в начале `T1Admissible.v` по тексту §13.1.
- `T1'_h` (`TheoremsA.v:29`): пункт (h). Равенство текста при общем M; совпадение списков страниц при общих M, Π, t и одном fac.
- `T1'_h'` (`TheoremsA.v:50`): следствие (h′) при K4 для любого манифеста с записями `M₁.E ++ M₂.E`.

Источники пунктов (все леммы в `T1Admissible.v`):

| Пункт | Лемма | Из чего |
|---|---|---|
| κ = KQ, `sk.items[i] = SQ…` | `T1_admissible` | совпадение пар (pid, kind) через `aligned_index`; `AdmQ` вне SQ ложно |
| (a) | `T1_a_of_AQ1` | AQ1 дословно |
| (b) | `T1_b_of_AQ` | AQ2, AQ7 (`q.aoff = base + off`); граница `rlen` — K3 |
| (c) | `T1_c_of_AQ` | AQ3; длина и `valid` — L2_2 и K2 |
| (d) | `T1_d_of_AQ` | AQ7 и равенство заголовка в `Admissible_a` |
| (e) | `T1_e_of_AQ` | AQ4; вторая часть — L3_8 при `i = off` и `i = off + len` |
| (f), часть W4 | `T1_f_of_AQ` | `WF_K`, `Fresh` — `AdmUnit`; `Permitted` — AQ6; `t < q.vu` — `LeaseQOK_future` (AQ9 и `Fresh`, `MinOK` дважды) |
| (g) | `T1_g_of_AQ8` | AQ8 (`PageOK`), три случая |
| (h) | `T1_h_admissible` | (b)–(d), L3_2 для текста, L3_3 для страниц |
| (h′) | `T1_h'_admissible` | (b)–(d), K3 каждого манифеста, `K4_slice_agree` |

Предварительное соответствие из задания подтверждено, с двумя уточнениями. (1) Для (h′) L3_2 неприменима: она требует `WF_K` объединённого манифеста, а посылка (h′) — только K4. Поэтому добавлена `K4_slice_agree` (K4 на объединении плюс K3 каждой записи из её собственного `WF_K`). (2) `T1_admissible` доказывает T1′ для любого выхода, принятого `Admissible_a`, а не только для `gate_a`; `T1'` — её композиция с T4. `T1Admissible.v` не зависит от `GateA`, `GateARefl`, `GateASound` (проверяется в сценарии).

Формулы не ослаблены и посылки не добавлены. Обобщения по сравнению с §13.1: в (h) и (h′) 𝒫 у двух DQ может различаться; в текстовой части (h) могут различаться Π, c, t, H, O и u.

**Не доказано в W4 (вне объёма):** третий пункт (f) — `Fresh` и `Permitted` на `[t, q.vu)` и неизменность решения Q. Закрывается после W6 через STAB_a.

### Примеры (`ExamplesW4.v`)

- Позитивные: собранный прогон W2 с Verified на двух страницах, из T1′ получены Covered, PgCoh, PagesRel и CanonSet (`positive_verified_page_facts`); фрагмент с base 3 и off 1, аналог E-05 (`fragment_absolute_coordinate`); TextOnly при страничном конфликте и fallback (`textonly_conflict_facts`).
- Отрицательные, для любого u: текст вне единственной записи не выдаётся (`text_outside_source_never_released`); отозванная запись не даёт DQ (`revoked_entry_never_quoted`); буква с харакатом не разрезается, M1.1/B-01 (`cluster_never_split`).
- Конфликтные: страничный конфликт исключает Verified для любого u (`page_conflict_excludes_verified`), без fallback — DW unverified_page; A1-F01/M1.5 — один локатор в двух манифестах с разным текстом, K4 на объединении нарушено, внутри одного манифеста единица удерживается (`cross_manifest_runs`, `cross_manifest_union_violates_K4`).

### Проверки

Команда (локально, чистая копия точного SHA):

```bash
verification/evidence-agent/tools/reproduce-at.sh 0652fdb6a5b1f6a56be6b77f13688a81a0237d61 \
  verification/evidence-agent/reviews/w4/reproduce.sh
```

Rocq 9.1.1, OCaml 5.4.1. Время 603 с, код выхода 0, последняя строка `W4 MACHINE PASS (machine criteria only; semantic acceptance separate)`.

| Критерий | Результат |
|---|---|
| Frozen A1-r4 и A1-r5 | blob совпадают |
| Принятые `.v` на SHA W0, W1, W2, W3 | 18, 31, 49, 59 blob совпадают |
| Все `.v` и материалы рецензий на базе W4 | 97 blob совпадают; префикс `_CoqProject` не изменён |
| `Axiom`, `Parameter`, `Admitted`, `admit`, `Classical` и т. п. | нет |
| Guard W3: независимость `AdmissibleA` от Alg/Refl/GateA | пройден |
| Guard W4: `T1Admissible` не достигает `GateA*`, `AdmissibleAUnique`, примеров и аудитов | пройден |
| Сборка 58 модулей `_CoqProject` и регрессий IndependentW1R5, IndependentW2, RunAnchor, FinalCases, IndependentW3 | пройдена |
| Прежние аудиты: Audit, AuditW1Boundary, AuditW1Policy, AuditW2, AuditW3; IndependentW1R5, IndependentW2, IndependentW3 | 20, 4, 11, 18, 78; 3, 4, 10 закрытых, как прежде |
| `AuditW4`: все Lemma/Theorem/Example W4-модулей, включая `T1'`, `T1'_h`, `T1'_h'` | 54/54 `Closed under the global context` |
| `rocq check`, 16 корневых модулей | PASS |
| Мутанты | 12/12 отвергнуты ошибкой внутри целевой леммы |
| После мутантов | исходники восстановлены, W4-модули пересобраны, 54/54, `rocq check` AuditW4 PASS |

Мутанты (сценарий, раздел mutation tests). Для каждого в `ExamplesW4.v` есть опровержение мутированной формулировки.

| Пункт | Мутация | Отвергнут в | Опровержение |
|---|---|---|---|
| (a) | AQ1 без `¬RevE` | `T1_a_of_AQ1` | `mutant_revocation_refuted` |
| (b) | AQ2 без `1 ≤ len` | `T1_b_of_AQ` | `mutant_empty_span_refuted` |
| (b), (d), M1.2 | AQ7: `q.aoff = off` | `T1_b_of_AQ` | `mutant_relative_aoff_refuted` |
| (c) | AQ3: равенство длин вместо текста | `T1_c_of_AQ` | `mutant_same_length_text_refuted` |
| (d) | AQ7 без `q.kid = 𝒫.kid(M)` | `T1_d_of_AQ` | `mutant_manifest_digest_refuted` |
| (e), M1.1 | AQ4 без левого конца | `T1_e_of_AQ` | `mutant_left_boundary_refuted` |
| (f) | AQ6 без `Permitted` | `T1_f_of_AQ` | `mutant_permission_refuted` |
| (f) | AQ9: срок от времени 0 вместо t | `T1_f_of_AQ` | `mutant_lease_from_zero_refuted` |
| (g) | PageOK: TextOnly без fallback | `T1_g_of_AQ8` | `mutant_textonly_without_fallback_refuted` |
| (g), M1.6 | PageOK: Verified без PgCoh | `T1_g_of_AQ8` | `mutant_verified_without_coherence_refuted` |
| (h) | без `q₁.rev = q₂.rev` | `T1_h_admissible` | `mutant_h_without_revision_refuted` |
| (h′), M1.5 | без K4 на объединении | `T1_h'_admissible` | `mutant_h'_without_K4_refuted` |

Во время работы модули собирались через `tools/build.sh`; эти пошаговые сборки не считаются проверкой этапа.

**CI.** [Run 47237527211](https://github.com/sidrlab/Idris/actions/runs/47237527211) (`rocq.yml`, запуск тегом `e0a-w4-candidate`, коммит `0652fdb6a5b1f6a56be6b77f13688a81a0237d61`): завершён 2026-12-04, success, около 6,5 минуты. Закреплённый образ: Rocq 9.1.1, OCaml 4.14.2. Результаты совпадают с локальным прогоном: те же числа сверенных blob, оба guard, 54/54 закрытых в `AuditW4`, `rocq check` PASS, 12/12 мутантов отвергнуты в тех же леммах, `W4 MACHINE PASS`.

### Ограничения

- Механизация относится к модели, не к реализации. Примеры синтетические и не заменяют NV (W7).
- Мутанты охватывают не все пункты и не все способы ошибки. Не мутировались условия с двумя независимыми источниками: единственность записи в (a) следует и из AQ1, и из K1; `off + len ≤ |e.txt|` — и из AQ2, и из AQ3. Одиночная мутация там не делает формулировку ложной.
- Мутанты M1.3–M1.5 на уровне принятых Spec-модулей (`Covered`, `Live`, K4) не запускались: они ломают принятые доказательства W0–W2 раньше W4. M1.5 покрыт мутантом посылки (h′) и примером A1-F01; M1.3/M1.4 относятся к `cover`/L10.2 (W2) и T4 (W3).
- Набор мутантов W3 не перезапускался: исходники W3 сверены побайтно.
- Локальный прогон и CI выполнены разными версиями OCaml (5.4.1 и 4.14.2) при одном Rocq 9.1.1; сценарий проверяет только версию Rocq.
- Замечания W3-I-01, W3-I-02, W3-I-05 W4 не затрагивает. W3-I-03 снят запуском через `tools/reproduce-at.sh`. W3-I-04 для W4 учтён: каждая мутированная формулировка опровергнута в `ExamplesW4.v` (`mutant_*_refuted`).

**Следующий шаг:** рецензия кандидата `0652fdb` по заданию выше (AGENTS.md, цикл этапа, п. 3).
