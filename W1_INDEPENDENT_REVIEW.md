# Независимая научно-техническая экспертиза A2/W1

Дата: 2026-12-01. **Вердикт: REVISE** — существенный дефект выразительности frozen A1-r4 (W1-S1-01), не установленный дефект доказательства W1. Не объявлять W1 принятым, не переходить к W2 до решения владельца и контрольной приемки.

## 1. Объект, метод и пределы

- Доказательства: 8cf10aab74cceecfcf8d489783cdd96067ef3879.
- Документация: c02d4b50f0240673d6e7958985689a06732eca62 (только W1_STATUS.md).
- Frozen: 8bb45d626aac07efe014a749483e55f020ecd716, blob f549e4266778ed9e96235ba97fa9ad2c38f915f8.
- W0: 7550847ab4341efd8b2a69c15acb567bc766a079; решение cee6c71e565fa33e36da52aa8788d8b960092586.
- Исследованы VISION, ARCHITECTURE, ROADMAP, AGENTS, DECISION §§7–8, PROOF_PLAN §6, W0/W1_STATUS, PR 8–11 (метаданные и описания, не все комментарии и патчи), нормативные положения A1 §§2–5, 10–11, 13.5 (список отражений), 14.1, 15, 18, 20, релевантные выдержки A1_ANALYSIS. Полные файлы A1 были получены через GitHub, но построчная рецензия всех остальных разделов A1 и A1_ANALYSIS не заявляется.
- Все 11 новых .v W1, _CoqProject и штатный workflow прочитаны; для транзитивных зависимостей использованы принятые W0, их граф и необходимые определения Types, TextSpec/TextAlg/TextRefl, ManifestSpec/ManifestAlg. Повторная полная семантическая приемка W0 не входит в эту рецензию.
- GitHub-коннектор; локально отсутствуют rocq/coqc/opam и доступ к GitHub через git (DNS). Поэтому отдельная воспроизводящая сборка организована на ветке рецензии с тем же закрепленным образом. Запуски и фактические результаты ниже.
- Ветка review/a2-w1-sol создана от документационного SHA. Никаких правок frozen, принятых .v W0, исходников W1, их штатной конфигурации, merge или W2.

## 2. Интегритет и фактические данные исходного CI

Сравнение W0...W1: W1 на 9 коммитов впереди W0, ни один принятый .v не изменен. Frozen...W1: 25 коммитов впереди. W1...handoff: 1 коммит, только W1_STATUS.md.
Независимый запрос двух полных Git trees (recursive, truncated=false) подтвердил совпадение **18 из 18** blob SHA принятых .v W0. Frozen и W1 blob A1_SPECIFICATION.md одинаковы. Это проверка идентичности Git-объектов, не только заявления автора.
Примеры: Types.v c946e46cca68cb26f6580e58983562af204bb24d; ManifestSpec.v 0f30f5bfae046164282bbbd753d01374aa20e846; ManifestRefl.v 155ee2a6cc7b1e999fa5c7d51e535395779b3c47; Audit.v c4bb32adc47a3360c593ed59897db91124501137.

Исходный CI https://github.com/sidrlab/Idris/actions/runs/46571224693, job 142382589829: прочитан фактический лог, а не только success. Rocq 9.1.1; 29 строк фактической компиляции; 42 строки Closed under the global context (45 текстовых вхождений вместе с 3 командами grep в прологе). 6+3+3 ранних W0, 20 финальных W0, 4 Boundary, 6 Policy. 10+21 синтетических Example W1 прочитаны и входят в скомпилированные модули. Kernel: Modules were successfully checked. Workflow проверяет frozen, diff W0, лексический запрет деклараций и выводы аудитов.
Это чужой успешный прогон, не самостоятельная сборка.

## 3. Матрица frozen → Rocq

| Цель | Источник | Проверенный экспорт | Сверка |
|---|---|---|---|
| L3.8 | §3.8 | BoundaryRefl.L3_8 | forall s g m e f i; WF_K, обе принадлежности, одинаковая erev, i<=length txt, замкнутое окно f, BoundaryOK → ask != Some false; не требует Some true |
| L4.1 | §4.2, §13.5 | BoundaryRefl.L4_1 | forall g e i, bstat=BYes iff BoundaryOK, включая вне текста |
| L5.1 | §5.5 | PolicyRefl.L5_1 | forall p q, eval=Allow iff Permitted; без WF, Fresh |
| L5.2 | §5.5 | PolicyRefl.L5_2 | forall p q t u, Fresh p t, t<=u<lease(p,q[t]) → Fresh p u AND полное eval равенство AND lease равенство |
| L5.3 | §5.4–5.5 | PolicyRefl.L5_3 | forall p q v, LeaseOK iff v=lease; без Fresh, WF |
| L5.4 | §5.4–5.5 | PolicyRefl.L5_4 | forall s p, wf_policy=true iff WF_Policy; буквальная ширина Pat, см. S1-01 |
| L5.6 | §13.5 | PolicyRefl.L5_6 | forall p t, fresh=true iff Fresh |
| L5.7 | §13.5 | PolicyRefl.L5_7 | forall p q ev as_ids P v, (forall x, In x as_ids iff P x) → LeaseQOK iff v=leaseQ; произвольный Prop, без вычислимости P |

Все восемь соответствуют буквальным frozen-формулам; лишних предпосылок не обнаружено. Scheme — явное обобщение константы ширины, g — явная параметризация оракула. Носители символические nat, не ограниченные автоматически; bounds отдельно. Внешние FV не подменены аксиомами. Дополнительные inline_safeb_ref и bidi_ctrlb_ref соответствуют §4.3, не являются доказательством Unicode UAX #9/#29.

### Границы

BoundaryOK — Some true или None с att; Some false приоритетен. L3.8 использует K3 для base+i-lo=|cl|+i и попадания в замкнутое окно. K7(c) исключает противоположные определенные ответы, K7(b) исключает опровержение att. None в другом окне остается возможным. Нет неявной предпосылки о корректности оракула, о полном окне или содержании Unicode. Delta 8294–8296, 8297; B-список 10,13,28,29,30,133,8233; ctrl 8234–8238,8294–8297 совпадают с §4.3. Баланс проверяется по всем префиксам и нулевому финальному счетчику.

### Политика

Op — 16 конструкторов в точности из §5.1, RelOp три выпуска, Prot дополнение. matches использует все поля кроме времени; Any совпадает и с None для провайдера, OneOf с None — нет. active полуинтервал [from,until). Все четыре Rev* — существование пары с theta<=t; повторные записи допустимы; только RevB снимает Allow, не Deny; RevO приоритет над всеми правилами. RevE/RevA намеренно вне eval, используются в gate/leaseQ. Алгоритм приоритета совпадает с §5.3: RevO → Deny Revoked; LiveDeny → Deny RuleDenied; LiveAllow → Allow; RevokedAllow → Deny Revoked; иначе Unknown. Свежесть не встроена в eval, поскольку G4 отдельный (не применять eval в реальной PEP без системной freshness).
Chg перечисляет начала и окончания всех matching rules, в том числе неактивных и Deny; сроки всех matching basis revocations; сроки object revocations. Избыточные точки безопасны, это срок верхней границы, не точное первое наблюдаемое изменение. chg_times_ref в обе стороны использует filter/map/flat_map и In. ChgK и chgk_times_ref учитывают только выбранное свидетельство и Anchor по точной посылке списка; дубликаты несущественны. MinOK задает нижнюю границу плюс принадлежность или cap; future_min_sound и MinOK_unique обеспечивают обе стороны L5.3/L5.7. Даже при stale и cap<=t леммы отражения сохраняются: lease не обязана быть будущей без Fresh. При Fresh и конечных данных lease>t математически следует из MinOK; L5.2 допускает пустой интервал без ложных гарантий.

### L5.2

no_change_before_lease из lease_sound и нижней границы исключает любую точку b в (t,u]; следовательно b<=t iff b<=u. active и RevB/RevO стабильны; matches не меняется при at_time. rule_flags_stable проверяет три флага deny_matchb, live_allowb, revoked_allowb. eval_stable отдельно сохраняет RevO и все три existsb, следовательно все конструкторы результата, включая причину отказа. Fresh следует из Hcap и нижней границы t. Для срока старое значение остается кандидатом cap либо будущей точкой >u, ограничивает все будущие точки, и L5.3 дает единственность. Граничный u=lease исключен правильно: в нем решение/причина может измениться. Нет подмены полной стабильности эквивалентностью Permitted.

### WF и auth

NoDup rid, ttl>=1, from<until для rules, все структурные bounds, iss+ttl без переполнения по §2. Правильные типы rvb (BasisId скаляр), rvo/rve/rva и policy_id (digest). Auth reviewer, tl, times и option time — скалярные; key/proto — digest. Длина auth ограничена. Семантическая уникальность (reviewer,proto,key), порядок времени, полномочия и смысл отзыва НЕ проверяются wf_policy; это E0b/публикатор, не E0a. Смысл §5.4 «auth не проверяется» — не семантически; общая bounded(Π) распространяется на данные, поэтому структурные bounds необходимы для §15. Это не нарушение CONS.

## 4. Независимость Spec/Alg/Refl

Прямые импорты:
- BoundarySpec → Types, ManifestSpec → Types, TextSpec → Types.
- PolicySpec → Types, TextSpec, PolicyTypes → Types.
- BoundaryAlg → Types, ManifestSpec, BoundarySpec; PolicyAlg → Types, TextSpec, TextAlg, ManifestAlg, PolicyTypes, PolicySpec.
- BoundaryRefl → BoundarySpec/Alg, ManifestSpec/Refl; PolicyRefl → PolicySpec/Alg, ManifestAlg/Refl.
Spec не импортирует Alg/Refl/Gate, включая транзитивное замыкание. Shared sotb/eotb и oracle входят в определение координат принятого W0; L4.1 является определительной согласно §11, не круговым доказательством. Shared delta в §4.3 — определение символа, а не решение balanced. Permitted, Fresh, Chg/ChgK, MinOK и WF_Policy не определены через eval, lease, existsb, wf_policy; независимость для AQ/AT сохранена. T4 еще не доказана: проверяется только готовность этого слоя. Спецификационный TCB остается, в частности Pat/m/bounded.

## 5. Реестр замечаний

### W1-S1-01 — HIGH / блокирует семантическую приемку. Дефект frozen A1-r4

§2 различает скалярные числа u64 и RevId digest шириной 8*hash_bytes. §5.1 Pat = Any | OneOf(list nat), единый нетипизированный носитель; §15 enc кодирует скалярное число в 8 байт. Реализация bounded_pat/ bounded_patb буквально ограничивает каждый элемент u64. m/matches не усекают RevId; поэтому дефект не скрытое ослабление L5.4 и не ошибка механизации. Имеется неоднозначность возможной контекстной интерпретации ширины, но в записанном универсуме кодирования и текущей буквальной механизации это реальное ограничение выразительности, несовместимое с объектно-специфическими правами для полноразмерных дайджестов.

Формальный контрпример (схема SHA-256): r1=2^64, r2=2^64+1. r1 != r2; r1,r2<2^256, но не bounded(r_i). Для bounded_pat p:
- p=Any: m(p,r1)=m(p,r2)=True.
- p=OneOf l: Forall bounded l, значит обе принадлежности ложны.
Следовательно forall p bounded_pat p -> (m p r1 <-> m p r2). В IndependentW1.v это обобщено символически (high_pattern_blind; high_revision_matches_indistinguishable), без материализации гигантских unary nat.
Для любых WF_Policy и двух запросов с одинаковыми прочими полями и такими r1,r2 все matching rules, active и basis-отзывы совпадают. Если оба не RevO, одинаковы все четыре результата eval. В частности желаемая функция Allow(r1,citation), Unknown(r2,citation) невозможна для двух неотозванных объектов. Даже без требования отсутствия RevO нельзя реализовать Allow для ровно одного высокого дайджеста и отказ всех остальных: если r1 Allow, Any-правило разрешает все высокие неотозванные объекты; rvo длины <2^64 не может перечислить 2^256-2^64-1 остальных. RevO глобален по операциям и монотонен в рамках политики, не является правилом ограниченного назначения. Возможность грубого Any или fail-closed не опровергает дефект. Для 256-битной ширины лишь 2^-192 пространства адресов представимо в OneOf.
Свойства T1'/T4/STAB могут оставаться истинными в слишком бедной модели, NV на малых/Any-свидетелях не выявляет дефект. Практический риск: чрезмерный запрет либо чрезмерное разрешение при обходе через Any, в PEP до необратимого раскрытия; это риск проектирования, не доказанный реальный инцидент.

Рекомендация: отдельная proposed ревизия A1: Pat<T> = Any | OneOf(list T); obj : Pat<RevId>, остальные поля типизированные скалярными ID, auth.tl : Pat<Lang>. Альтернатива явно определить контекстный codec/width per field, но типизированный вариант снижает риск перепутать ID. Не принимать решение владельца за него. Обновить §2, §5.1/5.4, §15 (encoding), соответствующие контракты и тесты; проверить L5.1–L5.4, L5.6/7, L3.8/L4.1 регрессиями, W0 оставить byte-identical. W2 (gate/RecPol/Page), W3 (Admissible/T4), W4 (T1'), W5 (T5), W6 (STAB), W7 (NV), W8 (audit) используют эту политику транзитивно; после начала W2 исправление дороже. До W2 разумнее снять блокер. E0b auth language ширина остается скалярной. Не менять цели и не исправлять код в этом PR.

### W1-S1-02 — MEDIUM / неблокирующее самостоятельно. Недостаточная чувствительность целевых теорем к причинам отказа

L5.1 отражает только Allow; L5.2 — стабильность результата, не правильность названия конструктора. Мутация ветви LiveDeny: Deny RuleDenied → Deny Revoked сохраняет обе математические формулы и доказательства W1, но меняет §5.3 и будущий mapping QS5/TS8. Точный код автора корректен по чтению; независимый reason_before_object_revocation фактически убил мутант. Рекомендуется отдельное независимое декларативное отношение полного решения или четыре iff для Allow, Deny RuleDenied, Deny Revoked, Unknown с точным приоритетом. Это усиление аудита, не изменение frozen восьми теорем. Мутация удаления rvo из Chg, напротив, фактически нарушила доказательство chg_times_ref. Скрипт проверяет обе в изоляции.

### W1-S1-03 — LOW / инженерное ограничение. Практическая вычислимость nat

Nat с 256-битными числами символически корректен, но не следует из тотальности, что наивная унарная редукция/экстракция пригодна для реальных дайджестов. bounded_widthb не вычисляет 2^w явно, однако Nat.div2 над унарным аргументом не превращает nat в эффективное представление. Не вычислять конкретный 2^64 в VM; доказать символически. Для Rust/codec/refinement провести отдельный spike binary/big-endian representation с сохранением равенства и порядка. Не дефект математической механизации и не основание менять W0.

## 6. Независимые тесты и воспроизведение

Файлы:
- verification/evidence-agent/reviews/w1/IndependentW1.v — 24 отдельных Example и 3 символических леммы/теоремы; без импортов ExamplesW1*. Тесты на изменение причины при объектном отзыве, provider-specific derived_display, отсутствие провайдера, разные Op, leaseQ, повторные и нерелевантные точки, auth semantic invalid / key/proto width, OneOf empty, конфликт/неопределенность окна, bidi и high-digest indistinguishability.
- verification/evidence-agent/reviews/w1/reproduce.sh — отдельная сборка всех 29 модулей и IndependentW1, audit/rocq check, два мутационных теста на временных копиях.
- .github/workflows/rocq-w1-independent.yml — только ветка рецензии; тот же образ rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba. Перед сборкой проверяет неизменность proof files/config/frozen и наследование.

Команды на машине с Docker/Git:
```bash
git clone https://github.com/sidrlab/Idris.git
cd Idris
git checkout review/a2-w1-sol
git merge-base --is-ancestor 8cf10aab74cceecfcf8d489783cdd96067ef3879 HEAD
git diff --exit-code 8cf10aab74cceecfcf8d489783cdd96067ef3879 HEAD -- 'verification/evidence-agent/rocq/*.v' verification/evidence-agent/rocq/_CoqProject research/evidence-agent/A1_SPECIFICATION.md
image=rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba
docker pull "$image"
docker run --rm -v "$PWD:/source:ro" --entrypoint bash "$image" -c 'eval "$(opam env)"; bash /source/verification/evidence-agent/reviews/w1/reproduce.sh /source'
```

### Фактический результат независимого прогона — PASS

Первые два запуска 46583705139, 46583730194 не дали успешной сборки из-за конфигурации рецензента (второй YAML поврежден строковой заменой); ошибки исправлены, исходники автора не затронуты. Окончательный проверенный коммит рецензии 99df6591b35a1fe253907c72d6b3f1124e482b6c; [независимый CI 46583807916](https://github.com/sidrlab/Idris/actions/runs/46583807916), job 142424639472: SUCCESS, изучен фактический лог. Проверка frozen, W0, всех входов proof SHA и конфигурации успешна. Rocq 9.1.1. Собраны 29 штатных модулей и IndependentW1.v (30 модулей суммарно); все 24 независимых примера и 3 символических доказательства скомпилированы. 44 фактических Closed under the global context, в том числе 2 дополнительных аудита high_pattern_blind и high_revision_matches_indistinguishable. Лексический запрет запрещенных деклараций пройден. Kernel: Modules were successfully checked; REVIEW baseline and independent tests PASS.

Мутация 1: после замены Deny RuleDenied на Deny Revoked PolicyAlg и PolicyRefl успешно компилируются. Независимый пример reason_before_object_revocation не компилируется (IndependentW1.v:19, Unable to unify Deny RuleDenied with eval cpol ...). Скрипт подтвердил REVIEW reason mutant: reflection survives; independent test rejects. Семантический дефект пропускается целевыми теоремами и ловится тестом; это реальный эксперимент, а не прогноз.

Мутация 2: удаление times_for объекта из chg_times. PolicyAlg компилируется; PolicyRefl не компилируется на chg_times_ref, строка 132, Found no subterm matching In ?y (?l ++ ?l0). Скрипт подтвердил REVIEW Chg mutant: reflection rejects. Конкретный математический контрпример к мутанту: cpol, t=10, u=18; mutant lease=25, но в u причина меняется с RuleDenied на Revoked. Так что L5.2 и отражение Chg действительно ложны для мутанта, а не только чувствительны к синтаксису. Обе мутации проводились в отдельных временных копиях, не в Git-истории проверяемой механизации.

Ограничение: сборка воспроизведена независимо в GitHub Actions, не на локальной машине. Аудит закрытого контекста относится к перечисленным утверждениям и их зависимостям; это не доказательство семантической адекватности спецификации.

## 7. Вывод

Статическая сверка всех восьми теорем и двух вспомогательных отражений: соответствие буквальному A1-r4; исходная машинная проверка подтверждена журналом. Существенная проблема обнаружена в общем спецификационном TCB: W1-S1-01. **REVISE**, не FAIL: нет основания отвергать корректные доказательства; требуется решение по модели, точечное обновление и повторная приемка W1. Владелец может принять ограничение осознанно только после явного изменения требований к объектным правам и оценки PEP; по текущему архитектурному контракту не рекомендую. Независимая машинная проверка и две мутации завершены; результаты выше. Не приступать к W2, E0b или P1, не выполнять merge.
