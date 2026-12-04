# Рецензия W4 — T1′, целостность цитаты

**Роль:** рецензент W4 (AGENTS.md, цикл этапа, п. 3). **Кандидат:** тег `e0a-w4-candidate` → `0652fdb6a5b1f6a56be6b77f13688a81a0237d61`, ветка `formal/a2-e0a-w4`. **База:** `2e9dfa61ad4d6774549aaae313ae1762ff70ba3d`. **Норматив:** frozen A1-r5 (`e0a-a1-r5-frozen`, blob `ac7cbdb…`) §13.1, строки 685–718; определения §1.4, §2, §3.2–3.5, §4.2, §5; DECISION §10.1–10.2, §13; задание W4_STATUS.md. Итог исполнителя прочитан на `902c48d`: после кандидата там изменён только W4_STATUS.md. Исходники кандидата не менялись.

Материалы: [IndependentW4.v](IndependentW4.v) (11 результатов, все `Closed under the global context`), [reproduce-independent.sh](reproduce-independent.sh), [VERIFICATION.log](VERIFICATION.log).

## 1. Соответствие формулировок §13.1

Опорные определения (RevE, Fresh, Permitted, WF_K, K4, BoundaryOK, ask, lo, hi, Covered, PgCoh, PagesRel, UsedSet, CanonSet) приняты в W0–W3 и совпадают с §3.2–3.5, §4.2, §5.

| §13.1 | Кандидат | Вывод |
|---|---|---|
| Заголовок: U = UnitOk⟨h, items⟩, items[i] = ⟨pid, κ, DQ q⟩ ⇒ κ = KQ, ∃ sk: dec_sk(u.sb) = Some sk ∧ sk.items[i] = SQ⟨pid, ev, off, len, preq⟩, ∃ e ∈ M.E | `TheoremsA.v:8–21` | Совпадает. Объект — `gate_a`: `T1'` = `T1_admissible` ∘ T4 (`TheoremsA.v:24`). Посылок сверх §13 нет. ev, off, len, preq однозначно определены sk, поэтому ∃ формулу не ослабляет |
| (a) e.id = ev, единственность, ¬RevE(Π, ev, t) | `T1_a`, `T1Admissible.v:19–21` | Совпадает |
| (b) 1 ≤ len, off + len ≤ \|e.txt\|; e.base ≤ q.aoff, q.aoff + len ≤ e.base + \|e.txt\|; rlen = Some L ⇒ q.aoff + len ≤ L | `T1_b`, 24–27 | Совпадает; абсолютные и относительные координаты не перепутаны |
| (c) q.txt = slice(e.txt, off, len), \|q.txt\| = len, valid | `T1_c`, 30–31 | Совпадает (о `slice` — W4-R-06) |
| (d) q.ev, q.off, q.len; q.rev, q.obj, q.orig; q.aoff = e.base + off; q.kid, q.ppid; h = ⟨sk.uid, 𝒫.kid(M), Π.pid, c, t⟩ | `T1_d`, 34–41 | Совпадает, все 11 равенств |
| (e) BoundaryOK на обоих концах; окна записей M той же ревизии, содержащие q.aoff или q.aoff + len, не дают Some false | `T1_e`, 45–51 | Совпадает; окно — замкнутый [lo, hi], как в L3.8 и K7 |
| (f), пункты 1–2: WF_K, Fresh(Π, t), Permitted(⟨c.subj, e.rev, citation, c.ter, c.pur, None, t⟩), t < q.vu | `T1_f`, 55–59 | Совпадает. Третий пункт отложен по заданию (W4-R-01) |
| (g) preq = None ⟺ NoClaim | `T1_g`, 64 | Совпадает, эквивалентность в обе стороны |
| (g) Verified ⇒ preq = Some⟨fac, _⟩, Covered, PgCoh, PagesRel(ps), CanonSet(as, UsedSet) с (M, Π, t, e.rev, fac, q.aoff, len) | `T1_g`, 65–71 | Совпадает; порядок AnchorId — по id_nat, как AnchorLt |
| (g) TextOnly ⇒ preq = Some⟨fac, true⟩ ∧ ¬(Covered ∧ PgCoh) | `T1_g`, 72–75 | Совпадает |
| (h) | `TheoremsA.v:29–40` | Совпадает. Посылки rev, aoff, len охватывают обе части. Обобщение — разные 𝒫. О лишней посылке «одно t» — W4-R-03 |
| (h′) K4 для M₁.E ++ M₂.E | `TheoremsA.v:50–58`, ∀ mu с entries mu = M₁.E ++ M₂.E | Совпадает: K4 зависит только от entries (`K4_entries_only`). Обобщение — разные 𝒫 |

**Независимая проверка.** В `IndependentW4.v` §13.1 записан заново, без `T1_*`:
- slice — как `firstn`/`skipn` (§2);
- StrictlySorted — по индексам (§1.4);
- оракул окна вызывается напрямую;
- 𝒫 один на оба DQ;
- объединение для (h′) — явный `mkManifest 0 (M₁.E ++ M₂.E) []`.

Доказано, что эти формулировки следуют из `T1'`, `T1'_h`, `T1'_h'` (`independent_spec_T1`, `independent_spec_h`, `independent_spec_h'`). Значит, формулировки кандидата не слабее прочтения рецензента.

**Независимость от алгоритма.** `T1Admissible.v` не достигает `GateA*`, `AdmissibleAUnique`, примеров и аудитов: guard W4 пройден. Из алгоритмических модулей в формулировку попадает только `slice` (W4-R-06). Тавтологии нет: q.txt = slice выводится из разложения AQ3 (`slice_middle`), а не из QS7.

**Тривиальность.** Не обнаружена: прогоны `gate_a` дают UnitOk с DQ вычислением, посылки (h) и (h′) выполнимы.

## 2. Примеры

- **Позитивные.** `positive_run` (= `assembled_exact_output`), `fragment_run`, `textonly_conflict_run`, `cluster_runs`, `cross_manifest_runs`, `two_revisions_run` — все `vm_compute; reflexivity`. Факты о них получены применением `T1'`.
- **Отрицательные.** `text_outside_source_never_released`, `revoked_entry_never_quoted`, `cluster_never_split` — для любого u (и любого p с данным gbw).
- **Конфликтные.** `page_conflict_excludes_verified` (для любого u), `textonly_without_fallback_withheld`, `cross_manifest_union_violates_K4`.

Все доказывают то, что заявлено в названии. Требование задания про TextOnly и страничный конфликт выполнено.

## 3. Мутанты

12/12 отвергнуты в целевых леммах. Каждое определение-копия (`AQ1_no_revocation`, `AQ2_maybe_empty`, `AQ7_relative_aoff`, `AQ3_same_length`, `AQ7_no_kid`, `AQ4_right_only`, `AQ6_dropped`, `AQ9_from_zero`, `PageOK_no_fallback`, `PageOK_no_coherence`) дословно равно результату подстановки в AdmissibleA. Утверждения двух мутантов (h) и (h′) равны мутированным формулировкам.

Ошибки компиляции — уровня скрипта («No product even after head-reduction», «Cannot find witness»). Смысловую ложность мутированных формулировок устанавливают `mutant_*_refuted`: каждое строит конкретную модель. W3-I-04 учтён.

Пробелы, перечисленные в «Ограничениях», указаны верно. Дополнительные мутанты рецензента — W4-R-07.

## 4. Сценарий reproduce.sh

Сценарий делает всё заявленное:
- сверяет blob frozen и принятых файлов (18/31/49/59/97) и префикс `_CoqProject`;
- проходит guard W3 и W4;
- собирает 58 модулей и 5 регрессий, сверяет прежние счётчики аудитов;
- проверяет полный охват AuditW4 через `cmp` (54/54) и `rocq check` для 16 корней;
- для 12 мутантов проверяет строку первой ошибки внутри целевой леммы и отказывается считать «inconsistent assumptions» отвержением;
- восстанавливает исходники.

Самопроверки рецензента:
- сценарий падает до сборки на изменённом принятом файле, явном `Axiom`, запрещённом импорте и изменённой frozen-спецификации;
- `reject_mutant` падает на неверной цели (ошибка в строке 85) и на выжившем мутанте.

Слабые места — W4-R-02 и W4-R-04.

## 5. Реестр замечаний

| ID | Класс | Суть | Доказательство | Рекомендация |
|---|---|---|---|---|
| W4-R-01 | NON-BLOCKING | (f), третий пункт §13.1 (строка 709). DECISION §13 откладывает «неизменность решения на [t, q.vu)». Задание и `T1_f` (`T1Admissible.v:55–59`) откладывают весь пункт, включая Fresh(Π, t′) и Permitted(…, t′), и Итог относит их к STAB_a. Обе части выводятся сейчас из T4 (AdmUnit, AQ6, AQ7, AQ9). Открытым остаётся только «решение Q не меняется» | Rocq: `IndependentW4.independent_f_interval` (строка 216): для DQ из gate_a и любого t′ с t ≤ t′ < q.vu выполнены Fresh(Π, t′) и Permitted(⟨c.subj, q.rev, citation, c.ter, c.pur, None, t′⟩). Вспомогательные леммы — `lease_bounds`, `permitted_until_change`. Closed | Задание выполнено буквально, поэтому замечание не блокирует. Владельцу: включить лемму в W4 (около 60 строк, доказательство готово) или явно записать, что отложен весь третий пункт. В Итоге сузить отложенное до STAB_a-части |
| W4-R-02 | NON-BLOCKING | Регулярное выражение `reproduce.sh:52` ищет ключевые слова только в начале строки и не ловит `#[local] Axiom` и `Local Axiom`. Неиспользуемая аксиома не видна ни Print Assumptions, ни `rocq check` без `-o`. Правило 3 AGENTS.md механически не обеспечено | Полный прогон сценария кандидата на клоне `0652fdb` с `#[local] Axiom w4_review_unused : False.` в ExamplesW4.v: W4 MACHINE PASS, код 0 (VERIFICATION.log, раздел 4). Гарантии T1′ не затронуты: все 54 результата закрыты | Для W8: искать после атрибутов и `Local`/`Global`; добавить Hypothesis, Variable, Conjecture вне секций; или `rocq check -o` / Print Assumptions по всем модулям |
| W4-R-03 | NOTE | Страничная часть (h), §13.1 строка 714: при одном M и Π посылка «одно t» избыточна. RevA монотонно по t, живые Anchor со временем только убывают, и PgCoh в более ранний момент фиксирует оба списка. `T1'_h` следует §13.1 дословно | Rocq: `independent_h_pages_any_t` (строка 261). Мутант X15 отвергается по форме доказательства при истинной формуле | Для W4 — ничего. Иллюстрирует W3-I-04: исполнитель такой мутант правильно не заявлял |
| W4-R-04 | NOTE | (1) `check_blobs` (`reproduce.sh:27–37`) при недоступном baseline печатает fatal, затем «Verified 0 accepted blobs» и проходит. (2) `! cmp -s` в строке 156 не работает под `set -e` | (1) Фиктивный SHA: код 0, «Verified 0» (VERIFICATION.log, раздел 5). В реальных прогонах 18/31/49/59/97, в CI fetch-depth 0 — риск не реализован. (2) `bash -euo pipefail -c '! true; echo reached'` → reached. Безвредно: grep -cF = 1 и old ≠ new | Для W8: `test "$n" -gt 0` или ожидаемые числа; `git cat-file -e`; `if cmp …; then exit 1; fi` |
| W4-R-05 | NOTE | Итог (`902c48d`) называет обобщением, что «в текстовой части (h) могут различаться Π, c, t, H, O и u». §13.1 это уже допускает: «при одном M (в одной или разных единицах)», одни Π и t требуются только для страниц. Настоящее обобщение — разные 𝒫 в (h) и (h′) | §13.1, строки 714–718; `independent_spec_h` выводит вариант с одним 𝒫 | Уточнить формулировку в Итоге |
| W4-R-06 | NOTE | (c) использует `slice` из `TextAlg` (`T1Admissible.v:9, 31`). Определение `firstn len (skipn off x)` совпадает с §2 (строка 65). Тавтологии нет: (c) выводится из AQ3 | `independent_spec_T1` записывает (c) через firstn/skipn и закрывается конвертируемостью | По желанию — комментарий в T1Admissible |
| W4-R-07 | NOTE | 16 дополнительных мутантов. X01–X14 отвергнуты в ожидаемой лемме: eid в AQ1; \|q.txt\| = len в AQ3; q.len, q.rev, q.ppid в AQ7; h.uid; WF_K и Fresh в AdmUnit; ветка None, fac у Verified, PagesRel, CanonSet в PageOK; aoff в (h) и (h′). X15 — см. W4-R-03. X16 (AQ5, c.sel не входит в §13.1) выживает, как и должен | `reproduce-independent.sh`, раздел 2; VERIFICATION.log, раздел 3. Для X01–X14 смысловые опровержения в Rocq не строились, есть только рассуждение | Для W8: X01–X12 в регрессии с опровержениями. Вторая часть (e) (K7, L3.8) и K-условия не мутировались: они в принятых модулях |

## 6. Вердикт

**PASS WITH NON-BLOCKING REMARKS.** BLOCKING — нет. NON-BLOCKING — W4-R-01, W4-R-02. NOTE — W4-R-03…07. Машинный прогон кандидата на точном SHA прошёл (VERIFICATION.log, раздел 2). Независимый сценарий прошёл (раздел 3). W4-R-01 требует решения владельца об объёме (f) до или при приёмке. W4-R-02 и W4-R-04 — для сценариев W8.
