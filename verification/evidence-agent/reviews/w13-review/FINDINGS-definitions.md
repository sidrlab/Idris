## Рецензия определений W13 (T4r.D), ревизия `08781f46fcc8425af927909e827afcb6be643e7c`

**Вердикт: PASS.** BLOCKING и NON-BLOCKING замечаний нет, есть четыре NOTE.

Каждая строка таблиц T4R (`f2a22e5`, DECISION §54) и формула R проверены в Rocq против моей второй, независимой записи текста T4R. Эквивалентность доказана в обе стороны для каждого кода Reason. Транзитивных зависимостей от `*Alg`, `*Refl`, `GateA*`, `GateB*` нет.

### Таблица замечаний

| ID | Класс | Суть | Доказательство | Рекомендация |
|---|---|---|---|---|
| W13-D-01 | NOTE | Данные QS1a (и `∃ x` в SegOK на TS7) единственны только при K1, данные TS1 — только при NoDup pid. K1 даёт G2, NoDup — G6 вместе с выравниванием. Без K1 у цепочки QS бывает два первых сбоя. Это согласуется с T4R («единственность … следует из K1») и с заданием (работать в области второй части R). `FirstFailureSpec.v:105-107, 137, 146-148` | `IndependentW13.v:781` `qs_needs_K1`: манифест с двумя записями id 1. Одна запись даёт `bad_span` на QS2, другая — `unverified_boundary` на QS3b, при этом `¬K1`. | В T4r.5 формулировать полноту, несовместимость и `∃!` для QS/TS с посылками, выведенными из G(sk): K1 и NoDup pid. Не формулировать их как универсальные свойства цепочек. В AUDIT указать эти посылки как фактические. |
| W13-D-02 | NOTE | R наблюдает только DW. Два решения без DW неразличимы для любой цепочки. Значит, одна R допускает DT на позиции SQ или DQ на позиции ST при полном успехе. Это ровно формула T4R. Задание отдаёт успешные значения T4 и T4c. В T4 `AdmT_a … (SQ…) = False` и `AdmQ … (ST…) = False`. `FirstFailureSpec.v:197-198` | `IndependentW13.v:804` `observation_ignores_success_value` | В AUDIT и итоге указать, что выход описывают T4r, T4 и T4c вместе. Не утверждать, что R определяет V. |
| W13-D-03 | NOTE | Комментарии. В `FirstFailureSpec.v:1-2` ссылка на T4R.md без ревизии `f2a22e5`, хотя после неё файл менялся в `f006b0f`. Изменились только преамбула и примеры, формула и таблицы те же (проверено через diff). В `FirstFailureSpec.v:87-88` написано «window-relative offset», но аргумент `a` отсчитывается от `x.txt`, сдвиг на `|cl|` делает `boundary_oracle` (`BoundarySpec.v:4-5`). | Чтение кода и `git diff f2a22e5 08781f4 -- T4R.md` | По желанию уточнить комментарии. Определения не менять. |
| W13-D-04 | NOTE | Глобальные однобуквенные имена `G` и `R` в репозитории часто служат локальными именами гипотез: `ExamplesW10.v:86` `assert (R : Run …)`, `TheoremsT7.v:157`, `PageRefl.v:131`. Коллизий с глобальными определениями нет, проверено grep по всем `.v`. | grep | В формулировках W13 и в STATEMENTS/AUDIT лучше писать `FirstFailureSpec.R`/`G` или не называть локальные гипотезы R и G. |

### Что подтверждено (без замечаний)

- **Строки таблиц.** Для каждой из 6/8/10/1 строк G/QS/TS/SX доказаны равносильности `First ↔` плоская запись строк T4R и `Success ↔` конъюнкция всех Pass. Это леммы `G_first`, `G_full_prefix`, `G_success`, `QS_first`, `QS_success`, `TS_first`, `TS_success`, `SX_first`, `SX_no_success` в `IndependentW13.v:400-490`. Значит, совпадают форма данных префикса и переходы, индексы строк с нуля, порядок строк, условие нарушения вместе с кодом, обе ветви TS2/TS4 и no_row. Полный префикс G с данными sk равносилен G(sk).
- **Формула R.** Доказано `R ↔ R_alt` (`IndependentW13.v:506`). `R_alt` — вторая запись формулы T4R: `∀ i < length S`, `nth`, три импликации по виду sᵢ, одна пара h,I для всех i и всех 26 причин, заголовок `⟨sk.uid, kid M, Π.pid, c, t⟩` и выравнивание.
- **Таблица прав.** EvalResult совпадает с таблицей прав T4R через `Oᵣ`, `D`, `A`, `B` (`perm_pass_iff`, `perm_fail_iff`). Запросы `citation_req`, `translation_req`, `display_req` совпадают с `⟨c.subj, rv, op, c.ter, c.pur, prv, t⟩`. Счётчик `key_count` учитывает точные копии (`cnt_key_count`). RecBind и RecPol совпадают с §8.2, BoundaryOK — с §4.2.
- **Порядок на конфликтах T4R:**
  - G2/G3: `invalid_snapshot` и `¬R … (UnitW invalid_policy)`;
  - QS2/QS5: при `len = 0` всегда `bad_span`;
  - QS3a/QS3b: No и Unk в обоих порядках концов дают `bad_span`, контроль с двумя Unk даёт `unverified_boundary`;
  - TS2: при пустом pay `missing_payload`;
  - TS8: Unknown и Deny(rule) дают `permission_unknown`, Allow и Deny(rule) дают `permission_denied`;
  - SX: только `unsupported_type`.
- **Дисциплина чтения.** `G p e u = G p e' u'`, если совпадают sb, M, Π, c, t: цепочка G не читает pay, H, O. First и Success цепочки TS зависят от I только через I[j] при j < i. Текущее решение, его причина и последующие строки не читаются.
- **Вспомогательные определения и типы W2Types/Types.** Сверены с A1-r5 §§3–10: все поля и конструкторы, их порядок, 26 причин без E0b. WF_Policy включает представимость auth (§10.1). PageRange берёт запрошенный диапазон `base+off` (§10.2). Выбор AQ2, AQ5, AT1, AT3 для строк T4R верен.
- **Решения исполнителя из задания:** nth_error с явным `∃ x`, EvalResult вместо ReleaseResult, одна строка на запрос права, общий PrefixData с no_row. Все корректны.
- **Доказуемость T4r по чтению, не доказано.** Строки согласуются с шагами `gate_a`: lookup при K1, bstat через `L4_1`, cover через `L10_2_none`, segmentsb через `segments_ref` (lookup совпадает с `∃` при K1), eval через `eval_result_ref`, find_basis через `T4c_basis`. Все 22 леммы, названные в задании, существуют.
- **Исходники.** Принятые исходники не менялись: относительно `e0a-w10-accepted` в `.v` добавлен только `FirstFailureSpec.v`, в `_CoqProject` — одна строка в конце. Blob A1-r5 — `ac7cbdbe…`.

### Что запускал

- `tools/build.sh`: exit 0, «Build OK», 83 модуля. Рабочее дерево `rocq/` совпадает с `08781f4`.
- `IndependentW13.v` поверх копии библиотеки вне репозитория: 29 из 29 «Closed under the global context». `rocq check -o … Idris.IndependentW13 Idris.FirstFailureSpec`: exit 0, «Axioms: <none>».
- `reviews/w13-review/reproduce-independent.sh` (git archive точного SHA, чистая сборка 83 модулей, изолированная компиляция FirstFailureSpec с 15 модулями замыкания): exit 0 за 402 с, последняя строка «IndependentW13: 29/29 closed, rocq check -o PASS, no axioms».

### Что не запускал

- `reviews/w13/reproduce.sh` — на этом SHA его нет.
- `tools/reproduce-at.sh`, `tools/check-package.sh 13`, мутанты, CI — локальный цикл, DECISION §51.
- Универсальную T4r и леммы T4r.5–T4r.8 не трогал.

Ветку не переключал, исходники кандидата не менял, ничего не коммитил и не пушил, к GitHub не обращался.

### Файлы рецензента (не закоммичены)

В каталоге `/home/ali/projects/Idris/Idris-spec-review/verification/evidence-agent/reviews/w13-review/`:
- `IndependentW13.v`
- `reproduce-independent.sh`
- `VERIFICATION-definitions.log`

Исполнителю нужно сохранить этот ответ дословно в `FINDINGS-definitions.md` и закоммитить файлы рецензента с префиксом `review(w13):`.
