## Итоговая рецензия W7 (A1-r5 §13.5): ревизия `2b549c32d711cdad83f9b09984fb609d51863401`, режим «итог»

**Вердикт: PASS WITH NON-BLOCKING REMARKS.** BLOCKING-замечаний нет. Есть одно NON-BLOCKING: в `W7_STATUS.md` нет раздела «Итог». Остальные три замечания — NOTE.

Все теоремы и определения я сверил с текстом §13.5 по пунктам. Формулировки совпадают со спецификацией: те же кванторы, их порядок ∀𝒫 → посылки → ∃ Env, u, те же посылки, а объект теорем — `gate_a`. Лишних посылок, ослабленных формул и тривиально истинных утверждений нет. NV-SIG и NV_sat записаны в форме из решения владельца (DECISION §21). Все пять мутированных формулировок действительно ложны, это доказано в Rocq. CI прошёл на точном SHA.

### Что проверено по пунктам

**1. Соответствие формулировок спецификации.**
- Блок формулировок `NonVacuityA.v:42–99` после рецензии определений (84628f8) не менялся. В файле изменилась только строка импортов (`:6–8`); добавленные модули не перекрывают ни одно имя из формулировок (проверено grep). `NonVacuitySpec.v` не изменился вовсе.
- Посылки NV_a: ℓ_H ≥ 1, NV-GB, NV-DEC, N_max ≥ 2; у (iii) добавляется NV-FR. Это ровно список §13.5 — «для каждой схемы с ℓ_H ≥ 1 и всех 𝒫 этой схемы … при N_max ≥ 2».
- Свою переформулировку §13.5 я записал заново: собственные NV-GB, NV-FR, NV-DEC и полное имя `Idris.GateA.gate_a`. Затем доказал, что теоремы кандидата из неё следуют: `rv_NV_a_i` … `rv_NV_a_iv` (`IndependentW7Final.v:201–261`).
- Для (iii) выведено самое сильное прочтение: условия gbw = None и `base + off ∈ att` выполнены для каждой e′ ∈ M.E с e′.id = q.ev, а не только для какой-то одной. Доказательство идёт через K1 из `wf_K` и L10_3.
- NV_sat доказана и в более сильном порядке кванторов ∃𝒫 ∀C ∃sig_ok (`rv_NV_sat_strong`).
- Совместное утверждение §13.5 «NV_sat вместе с NV_a дают непустой выпуск» тоже доказано: есть одна 𝒫 в области, на которой выполнены все четыре заключения (`rv_nonempty_release`).
- `NV_a_P0` выведена применением универсальных теорем (W7-D-01 исполнено).
- Свидетели (`NonVacuityA.v:103–146`) поле за полем совпадают с A1_ANALYSIS §4.5.

**2. Примеры (`ExamplesW7.v`).**
- Позитивные: при 𝒫₀ вычислением получаются точные выходы, включая `Verified 40 [0] [1]`, aoff = 1 при off = 0 и `Verified 40 [0;1] [1;2]`.
- Отрицательные: без ρ_d перевод удерживается с причиной `permission_unknown`; при ℓ_H = 0 — `invalid_snapshot`.
- Конфликтные: при `Some false` — `invalid_snapshot`. Это K7(b): от 𝒫₀ параметры отличаются только ответом оракула в одной точке. При `Some true` цитата выпускается, но `boundary_oracle = Some true` и `¬NV_FR`.
- Опровержения формулировок без посылок области универсальны: `nmax1_no_two_items` и `width0_not_NV_a_iv` — для всех 𝒫, Env и u; для (iii) без NV-FR — `P_all_true`.

**3. Мутанты.**
- Все пять делают gate строже и отвергаются внутри целевых доказательств (строки ошибок 202, 261, 254, 290, 237 `NonVacuityA.v`).
- Опровергнуты все пять мутированных формулировок. Мутант 1 — у кандидата и у меня, при 𝒫₀. Мутанты 2–5 — у меня, сразу для всех 𝒫, Env и u (`IndependentW7Final.v:367–466`).
- Связь с текстовыми мутантами сценария проверена машиной. Мой скрипт строит `GateAM1.v` … `GateAM5.v` теми же строками и тем же awk; каждая копия отличается от `GateA.v` ровно одной строкой. Мутированные компоненты равны аргументам копии `gate_x` по `reflexivity` (`IndependentW7FinalLink.v`). При исходных аргументах `gate_x` — это `gate_a`: `gate_x_id`, тоже по `reflexivity`.

**4. Сценарий `reviews/w7/reproduce.sh`.**
- Есть всё, что требует задание: сверка blob, регрессии вплоть до `IndependentW7`, guard'ы W3–W7, аудит 57/57 со сравнением множеств, `rocq check`, сверка текста первого мутанта с копией и восстановление библиотеки.
- Guard W7 падает при нарушении, проверено на изменённом `rocq dep`:
  - при ребре `NonVacuitySpec → GateA` и при ребре `NonVacuitySpec → ManifestSpec`;
  - при `NonVacuityA → TheoremsA` (сообщение «reaches GateA through TheoremsA»);
  - при удалённом прямом ребре `NonVacuityA → GateA`.
- Слабое место — тексты формулировок сценарий не закрепляет (W7-R-03).

**5. CI.**
- Запуск 47489743954: push тега `e0a-w7-candidate`, headSha `2b549c3…`, conclusion success, 10 мин 58 с.
- По журналу:
  - Frozen ac7cbdb…;
  - blob'ы 80/135/4;
  - guard'ы W3–W7 passed;
  - 74 модуля;
  - `W7 assumption audit: 57/57 closed`;
  - `* Axioms: <none>` и остальные три пункта `<none>`;
  - `Rejected mutant` ×5;
  - `Restored W7 library`;
  - `W7 MACHINE PASS`.
- Сомнений журнал не вызывает. Записано в `VERIFICATION.log`.

### Замечания

| ID | Класс | Суть | Доказательство | Рекомендация |
|---|---|---|---|---|
| W7-R-01 | NON-BLOCKING | В `W7_STATUS.md:107–109` вместо итога «Пока нет». Задание требует обосновать решения в итоге (`:25`), описать расхождения свидетелей §4.5 (`:13`) и оставить итог внизу файла (`:72`). Сейчас обоснования есть только в комментариях `NonVacuityA.v:35–37, 44–52, 62–66`. Класс выбран как у W6-R-01. | `git show 2b549c3:…/W7_STATUS.md`. Моя сверка: расхождений с принятыми типами и errata нет. §4.5 не фиксирует часть значений, их выбрал исполнитель: `basis_w = ⟨0, None, 0⟩` (`:119`), label a₂ = [50] (`:144`), H = [Π] и O = [] в (iii) и (iv) (`:137`, `:146`), u без payload (`:121`). | До PR дописать итог: пять решений из задания, перечисленные выборы, результаты CI и локальных проверок. |
| W7-R-02 | NOTE | У мутантов 2–5 в кандидате нет опровержения мутированной формулировки. Решение владельца (DECISION §21) это допускает. | `IndependentW7Final.v`: `mutant2_iii_false` … `mutant5_ii_false` и `mutant1…5_statement_false`. Связь с текстовыми мутантами — `IndependentW7FinalLink.v`, 6/6 закрытых. | Включить `IndependentW7Final.v` и `IndependentW7FinalLink.v` вместе с генерацией `GateAM*` в совокупную регрессию W8, по образцу W6-R-02. |
| W7-R-03 | NOTE | Сценарий не закрепляет тексты формулировок: `NonVacuitySpec.v`, `NonVacuityA.v:42–99`, опровержений области `ExamplesW7.v:128–208`, `mutant_nmax_off_by_one_refuted` и тип `NV_a_P0`. Проверяются только типы пяти теорем (`reproduce.sh:271–276`). Регрессия `IndependentW7` закрепляет лишь `NV_GB` и `NV_a_iii_at`. Тот же класс, что W6-R-03. | `git diff 84628f8 2b549c3`: в блоке формулировок изменились только импорты. Мои `rv_NV_a_*` с полными именами собираются. | В W8 сверять отпечатки формулировок или держать `IndependentW7Final.v` в регрессии: он закрепляет направление «теорема ⇒ переформулировка по спецификации». |
| W7-R-04 | NOTE | Доказаны утверждения сильнее заявленных, а не слабее: (iii) для каждой записи цитаты, NV_sat в порядке ∃𝒫 ∀C, совместное утверждение §13.5 на одной 𝒫 в области. | `rv_NV_a_iii`, `rv_NV_sat_strong`, `rv_nonempty_release`: 15/15 закрытых. | Действий не требуется. |

### Что запускал
- `gh run list --workflow rocq.yml`, `gh run view 47489743954 --json …` и `--log` — результаты выше.
- Чистая сборка `git archive 2b549c3` в каталоге вне репозитория (`make -j4`): exit 0, 129 с, 74 `.vo`. Там же:
  - `AuditW7`: 57/57 закрытых;
  - `rocq check -o` для `AuditW7`, `NonVacuityA`, `ExamplesW7`, `NonVacuitySpec`: `Axioms: <none>`.
- `git diff --name-status e0a-w6-accepted 2b549c3`: принятые `.v` не менялись, `_CoqProject` только дополнен в конце, blob frozen-спецификации прежний.
- `IndependentW7Final.v`: 15/15 «Closed under the global context». Первая попытка связать мутанты на уровне всего `gate_a` не прошла: копия объявляет собственный индуктивный тип `PlannedItem`. Связь перенесена на мутированный компонент, после этого `IndependentW7FinalLink.v` даёт 6/6.
- Пробы guard'а W7 на изменённом `rocq dep` — результаты в пункте 4.
- `bash verification/evidence-agent/reviews/w7-review/reproduce-independent-final.sh`: exit 0, 311 с. Собраны 74 модуля, `IndependentW7Final` 15/15, `GateAM1`…`GateAM5` скомпилированы, ссылки 6/6, `rocq check PASS, no axioms`.

### Что не запускал
- `tools/reproduce-at.sh` для кандидата: CI на точном SHA прошёл, журнал сомнений не вызывает.
- `reviews/w7/reproduce.sh` локально.
- `tools/check-package.sh` — это шаг 4 исполнителя.

### Файлы
Исходники кандидата не менял, ничего не коммитил и не пушил; ветка — `formal/a2-e0a-w7`, HEAD = `2b549c3`. Новые файлы не отслеживаются git:
- `/home/ali/projects/Idris/Idris/verification/evidence-agent/reviews/w7-review/IndependentW7Final.v`
- `/home/ali/projects/Idris/Idris/verification/evidence-agent/reviews/w7-review/IndependentW7FinalLink.v`
- `/home/ali/projects/Idris/Idris/verification/evidence-agent/reviews/w7-review/reproduce-independent-final.sh`
- `/home/ali/projects/Idris/Idris/verification/evidence-agent/reviews/w7-review/VERIFICATION.log`

Файлы рецензии определений (`IndependentW7.v`, `reproduce-independent.sh`, `VERIFICATION-definitions.log`, `FINDINGS-definitions.md`) не тронуты. Их blob'ы сверяет сценарий кандидата.
