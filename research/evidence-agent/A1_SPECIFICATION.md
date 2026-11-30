# A1 — математическая спецификация доказательного ядра E0a/E0b

Статус: **proposed**, ревизия **A1-r1** от 2026-11-30 — ответ на [независимую рецензию](../reviews/A1_REVIEW.md) (коммит `29f7f07`). Исходная ревизия A1-r0 — коммиты `a3c90d6`, `5cbd6dd`; она не переписывается, история изменений — в git и в [A1_ANALYSIS §10](A1_ANALYSIS.md#10-ответ-на-рецензию-a1-r1). Кандидат на фиксацию (freeze) формулировок. Документ не механизирован: код Rocq не создавался и не компилировался, ни одна теорема не доказана механически. Неформальные схемы доказательств ниже — аргументы для рецензента, не результаты. Механизация (AQ2) начинается только после независимой рецензии формулировок (условие C5) и отдельного разрешения владельца.

Документ уточняет [формальную постановку v0.2](FORMAL_MODEL.md) и предлагает решения всех пунктов ее [§8](FORMAL_MODEL.md#8-решения-a1-обязательные-до-механизации). Обоснования, отвергнутые альтернативы, анализ нетривиальности, контрпримеры и каталог отрицательных тестов вынесены в [A1_ANALYSIS](A1_ANALYSIS.md). План механизации — [PROOF_PLAN](../../verification/evidence-agent/PROOF_PLAN.md).

Основания: [ARCHITECTURE](../../ARCHITECTURE.md) v0.2 (I1–I13), принятые ADR-0003…0010, [решение владельца](../../docs/architecture-v0.2/DECISION.md) (D03, D07, D09, D10, требования A1-1…A1-5), [архитектурная рецензия](../../docs/architecture-v0.2/ARCHITECTURE_REVIEW.md) (AV-01…AV-16, C1–C8), заключение руководящего архитектора в PR №4 от 2026-11-30, [контракт R6](../../docs/specs/evidence-agent.md), [домен](../../docs/specs/domain.md), [безопасность](../../docs/specs/security.md), [перевод](../../docs/specs/translation.md), [reader](../../docs/specs/reader.md), предпосылки FV-A1…FV-A13 ([FORMAL_VERIFICATION §3](../foundations/FORMAL_VERIFICATION.md#3-явные-предпосылки)).

## Содержание

0. [Назначение и границы](#0-назначение-и-границы)
1. [Метатеория и соглашения](#1-метатеория-и-соглашения)
2. [Базовые носители](#2-базовые-носители)
3. [Манифест выпуска K](#3-манифест-выпуска-k)
4. [Границы графем и направление текста](#4-границы-графем-и-направление-текста)
5. [Политика Π](#5-политика-π)
6. [Контекст запроса](#6-контекст-запроса)
7. [Недоверенный вход: skeleton и T payload](#7-недоверенный-вход-skeleton-и-t-payload)
8. [Записи обработки PEP и история политик](#8-записи-обработки-pep-и-история-политик)
9. [Выход gate](#9-выход-gate)
10. [Функция допуска gate_a](#10-функция-допуска-gate_a)
11. [Независимый предикат допустимости](#11-независимый-предикат-допустимости)
12. [Проекции hi_Q и view](#12-проекции-hi_q-и-view)
13. [Теоремы E0a](#13-теоремы-e0a)
14. [E0b: рецензированный перевод](#14-e0b-рецензированный-перевод)
15. [Каноническое кодирование, дайджесты, подписи](#15-каноническое-кодирование-дайджесты-подписи)
16. [Обязательства системы вне чистой функции](#16-обязательства-системы-вне-чистой-функции)
17. [Предпосылки и границы доверия](#17-предпосылки-и-границы-доверия)
18. [Состав E0a и E0b, граница приемки E0a](#18-состав-e0a-и-e0b-граница-приемки-e0a)
19. [Сводка решений FORMAL_MODEL §8](#19-сводка-решений-formal_model-8)
20. [Процедура фиксации и рецензии](#20-процедура-фиксации-и-рецензии)
21. [Что спецификация не устанавливает](#21-что-спецификация-не-устанавливает)

## 0. Назначение и границы

Спецификация фиксирует:
- математические объекты ядра E0a и E0b;
- функции допуска и их полные определения;
- независимые декларативные предикаты допустимости;
- проекции hi_Q и view;
- формулировки теорем T1′, T4, T5, T7, non-vacuity и консервативности E0b;
- параметры модели и гипотезы, внешние предпосылки, границы доверия.

Спецификация не фиксирует реализацию на Rust, конкретный формат API, криптографические доказательства, юридический смысл прав, семантическое качество перевода и выбор фрагмента. Свойства β–ε ([FORMAL_MODEL §1](FORMAL_MODEL.md#1-предмет-и-границы)) не доказываются. Ничто здесь не означает «без галлюцинаций» вне доказанных предпосылок.

Соотношение с FORMAL_MODEL. A1 уточняет §2–§5 FORMAL_MODEL. Каждое расхождение перечислено в [A1_ANALYSIS §3](A1_ANALYSIS.md#3-найденные-разрывы-и-расхождения-с-v02). Расхождения становятся нормативными только после независимой рецензии и решения владельца. До этого оба документа остаются кандидатами контракта.

## 1. Метатеория и соглашения

**1.1. Логика.** Все определения интерпретируются во фрагменте исчисления индуктивных конструкций Rocq 9.x без дополнительных аксиом:
- носители — индуктивно заданные конечные данные первого порядка с разрешимым равенством;
- функции — тотальные, определяются структурной рекурсией;
- предикаты — в `Prop`, для каждого используемого в gate предиката есть булев разрешитель и лемма рефлексии.

Не используются исключенное третье, функциональная экстенсиональность и иррелевантность доказательств. Все сравниваемые выходы — данные первого порядка, поэтому теоремы о равенстве выходов в них не нуждаются.

**1.2. Параметры модели.** Функции реализации, которые модель не уточняет, образуют запись параметров 𝒫. Список параметров приведен в §17.1. Параметры передаются явно (поле записи или `Section Variable`), а не вводятся как глобальные `Axiom`/`Parameter`.

Теоремы безопасности (T1′, T4, T5, T7) формулируются для **всех** 𝒫, без гипотез о параметрах. Гипотезы о параметрах используются только в теоремах non-vacuity. Каждая такая гипотеза выполнима: модель приведена в [A1_ANALYSIS §6](A1_ANALYSIS.md#6-выполнимость-гипотез).

**1.3. Внешние предпосылки.** Предпосылки FV-A… (§17.2) не входят в Rocq. Они определяют, что теорема модели означает для реальной системы.

**1.4. Обозначения.**
- Списки: ⟨x₀,…,xₙ₋₁⟩, длина |x|, конкатенация x ++ y, элемент x[i].
- `take`, `drop`; срез `slice(x, o, n) := take n (drop o x)`.
- Полуоткрытый интервал [a, b) := {p ∈ ℕ | a ≤ p < b}.
- `Option`: None / Some v. Логические значения 𝔹 = {true, false}.
- Записи ⟨f₁ := …, …⟩, доступ к полю — через точку.
- `count(l, k)` — число элементов списка с ключом k.
- `sort` — сортировка по каноническому порядку §15; `sort_uniq` — сортировка с удалением повторов (множественная семантика; A1-r1, A1R-07).
- `compress` — удаление подряд идущих повторов.
- min по пустому множеству не определен; где он встречается, множество заведомо непусто.

**1.5. Метки.** [Решение §8.k] — решение пункта k FORMAL_MODEL §8. [Опр.] — определение. [Теорема], [Лемма] — утверждения для механизации. [Гипотеза NV] — гипотеза о параметре только для non-vacuity. [Внешняя] — предпосылка вне модели. [Система] — обязательство компонента вне чистой функции. [Открыто] — нерешенный вопрос.

## 2. Базовые носители

[Опр. 2.1]
```text
𝕊            := { n ∈ ℕ | n < 0x110000 ∧ ¬(0xD800 ≤ n ≤ 0xDFFF) }    -- скалярные значения Unicode
Text         := list ℕ ;   valid(x) :⇔ ∀ i < |x|. x[i] ∈ 𝕊
Bytes        := list ℕ с элементами < 256 (символически)
Time         := ℕ          -- тики доверенных часов; единица фиксируется схемой
идентификаторы (EvId, RevId, ObjId, FacId, AnchorId, PageIdx, PolicyId, RuleId, BasisId,
  SubjId, TerrId, PurpId, Lang, PropId, UnitId, RecId, ProvId, ModelVer, OriginId,
  ReviewerId, KeyId, ProtoId, ReportId, Digest) := ℕ
bounded(n)   :⇔ n < 2^64   -- требование канонического кодирования (§15)
```

Позиции и длины текста измеряются в скалярных значениях исходной TextRevision. Байты UTF-8 и единицы UTF-16 позициями не являются. Нормализация (NFC и др.) к исходному тексту не применяется.

[Решение §8.4, представление диапазона] Канонический диапазон — пара (offset, length) в скалярах. Обозначение [start, end) из [domain](../../docs/specs/domain.md) — производное: start = offset, end = offset + length. В каноническом кодировании оно не используется. Для Span, Anchor и сегмента T длина length ≥ 1.

[Лемма 2.2, срез] Если off + len ≤ |x|, то:
- |slice(x, off, len)| = len;
- ∃ y z. x = y ++ slice(x, off, len) ++ z ∧ |y| = off;
- valid(x) ⇒ valid(slice(x, off, len)).

## 3. Манифест выпуска K

**[Решение §8.1, гранулярность K; AV-03]** K в решении gate — манифест выпуска M: конечный набор неизменяемых записей Entry и Anchor, на которые ссылается единица.

- CorpusSnapshot в E0 не входит и в теоремах не участвует. Утверждения об отсутствии в E0 невозможны.
- Записи хранятся в контентно-адресуемом хранилище S, только для добавления.
- M строит доверенная функция assemble(S, sk) внутри границы gate+signer, и только по ссылкам skeleton (§16.1). Планировщик выбирает записи, но не создает и не изменяет их.
- Evidence acquisition во время ответа — защищенная операция через PEP (§16.4). Она добавляет в S новые записи с новыми адресами.
- Конкурентные acquisition не меняют уже использованный M: он адресуется дайджестом kid(M) и хранится вместе с подписанной единицей.
- Рост S не меняет прежних решений. Новый M означает новое решение.

[Опр. 3.2, Entry; Решение §8.2]
```text
Entry e := ⟨ id    : EvId        -- адрес записи в S; уникален в M
           , rev   : RevId       -- TextRevision
           , rlen  : Option ℕ    -- длина TextRevision в скалярах, если известна
           , obj   : ObjId       -- DigitalObjectRevision источника
           , base  : ℕ           -- base_offset фрагмента в TextRevision
           , txt   : Text        -- R[base, base+|txt|)   (FV-A4)
           , cl    : Text        -- левый контекст R[base−|cl|, base)
           , cr    : Text        -- правый контекст R[base+|txt|, base+|txt|+|cr|)
           , att   : list ℕ      -- подтвержденные границы графем (абсолютные позиции в R)
           , orig  : OriginId    -- ссылка на наблюдаемую запись импорта/acquisition
           ⟩
lo(e)  := e.base − |e.cl|            hi(e) := e.base + |e.txt| + |e.cr|
win(e) := e.cl ++ e.txt ++ e.cr
sot(e) :⇔ |e.cl| = e.base            -- окно начинается с начала ревизии
eot(e) :⇔ e.rlen = Some hi(e)        -- окно заканчивается концом ревизии
at(e,p) := Some win(e)[p − lo(e)]  при p ∈ [lo(e), hi(e)),  иначе None
```
Запись целой ревизии — частный случай: base = 0, cl = cr = ⟨⟩, rlen = Some |txt|. Абсолютный локатор цитаты (ev, off, len) — тройка (e.rev, e.base + off, len). Человекочитаемая метка транскрипции (например, номер страницы электронного издания) в гарантии E0 не входит. Если она показывается, то вычисляется из абсолютного локатора и метаданных ревизии и помечается как метка транскрипции, не факсимиле.

[Опр. 3.3, Anchor; Решение §8.3; AV-04]
```text
Anchor a := ⟨ aid : AnchorId, rev : RevId, off : ℕ, len : ℕ   -- покрывает [off, off+len) в rev
            , fac : FacId                                     -- FacsimileRevision
            , page : PageIdx                                  -- 0-базовый индекс страницы/файла
            , label : ℕ                                       -- печатная метка: атрибут, не ключ
            , st : {verified, candidate, unavailable}
            , basis : ⟨method : ℕ, reviewer : Option ReviewerId, prov : OriginId⟩ ⟩
```
Для заявления о странице годятся только Anchor со статусом verified из M.A. Смысл основания (basis) и верность Anchor изображению — внешние (FV-A6, измерение alignment). Зоны внутри страницы в E0 не моделируются, на заявление о странице они не влияют.

[Опр. 3.4, манифест и его корректность]
```text
Manifest M := ⟨ schema : ℕ, E : list Entry, A : list Anchor ⟩

WF_K(M) :⇔ K1 ∧ … ∧ K8, где          -- в A1-r0 условия назывались W1–W8 (переименованы, A1R-04)
 K1  NoDup(map id M.E) ∧ NoDup(map aid M.A)
 K2  ∀ e ∈ M.E. valid(e.txt) ∧ valid(e.cl) ∧ valid(e.cr)
 K3  ∀ e ∈ M.E. |e.cl| ≤ e.base ∧ bounded(hi(e)) ∧ (e.rlen = Some L → hi(e) ≤ L)       -- bounded(hi): A1-r1, A1R-16
 K4  (когерентность фрагментов) ∀ e₁ e₂ ∈ M.E. e₁.rev = e₂.rev →
        e₁.obj = e₂.obj
      ∧ (e₁.rlen = Some L → hi(e₂) ≤ L ∧ (e₂.rlen = Some L' → L = L'))
      ∧ ∀ p x₁ x₂. at(e₁,p) = Some x₁ → at(e₂,p) = Some x₂ → x₁ = x₂
 K5  ∀ a ∈ M.A. a.len ≥ 1 ∧ bounded(a.off + a.len) ∧ (∃ e ∈ M.E. e.rev = a.rev)
        ∧ ∀ e ∈ M.E. e.rev = a.rev → e.rlen = Some L → a.off + a.len ≤ L              -- ∀ по записям: A1-r1, A1R-27 п. 6
 K6  снято с уровня манифеста в A1-r1 (A1R-10): когерентность verified Anchor проверяется
     поэлементно для диапазона цитаты — PgCoh, §3.5. Условие K6 считается тождественно истинным,
     номер сохранен для устойчивости ссылок
 K7  (подтверждения и согласие окон; A1-r1, A1R-08)
     (a) ∀ e ∈ M.E. ∀ p ∈ e.att. e.base ≤ p ≤ e.base + |e.txt|
     (b) ∀ e e′ ∈ M.E. e.rev = e′.rev → ∀ p ∈ e.att. lo(e′) ≤ p ≤ hi(e′) →
            𝒫.gbw(win(e′), sot(e′), eot(e′), p − lo(e′)) ≠ Some false
     (c) ∀ e e′ ∈ M.E. e.rev = e′.rev → ∀ p v v′. p ∈ [lo(e), hi(e)] ∩ [lo(e′), hi(e′)] →
            𝒫.gbw(win(e), sot(e), eot(e), p − lo(e)) = Some v →
            𝒫.gbw(win(e′), sot(e′), eot(e′), p − lo(e′)) = Some v′ → v = v′
 K8  bounded для всех числовых полей и длин списков
```
wf_K — булев разрешитель WF_K (лемма рефлексии L3.5). K4 и K7(b), K7(c) — новые условия A1; согласованность страниц PgCoh (бывшее K6) проверяется поэлементно. В A1-r0 условие K7 сверяло подтверждение только с окном своей записи. Тогда подтверждение одного фрагмента могло противоречить окну другого фрагмента той же ревизии, и решение о границе в одной абсолютной позиции зависело от выбранной записи (A1R-08). Без K4 два фрагмента одной ревизии в одном манифесте могут предъявить разные скаляры для одной абсолютной позиции, и локатор перестает быть функцией (I9). Без K6 одна позиция может быть «подтверждена» на двух разных страницах ([A1_ANALYSIS §3](A1_ANALYSIS.md#3-найденные-разрывы-и-расхождения-с-v02), A1-F01, A1-F02).

[Опр. 3.5, покрытие страницами]
```text
-- A1-r1 (A1R-10): учитываются только Anchor, не отозванные в Π к моменту t (RevA, §5.2)
Live(M,Π,t,rev,fac,a) :⇔ a ∈ M.A ∧ a.st = verified ∧ ¬RevA(Π, a.aid, t) ∧ a.rev = rev ∧ a.fac = fac
PageAt(M,Π,t,rev,fac,p,g) :⇔ ∃ a. Live(M,Π,t,rev,fac,a) ∧ p ∈ [a.off, a.off+a.len) ∧ a.page = g
Covered(M,Π,t,rev,fac,s,n) :⇔ ∀ p ∈ [s, s+n). ∃ g. PageAt(M,Π,t,rev,fac,p,g)
PgCoh(M,Π,t,rev,fac,s,n)   :⇔ ∀ p ∈ [s, s+n). ∀ g₁ g₂. PageAt(…,p,g₁) ∧ PageAt(…,p,g₂) → g₁ = g₂
Used(M,Π,t,rev,fac,s,n)    := sort_uniq ⟨ a.aid | Live(M,Π,t,rev,fac,a), [a.off, a.off+a.len) ∩ [s, s+n) ≠ ∅ ⟩
PagesRel(M,Π,t,rev,fac,s,n,gs) :⇔ ∃ ⟨g_s,…,g_{s+n−1}⟩. (∀ p. PageAt(M,Π,t,rev,fac,p,g_p))
                                   ∧ gs = compress⟨g_s,…,g_{s+n−1}⟩
```
Заявление о странице — упорядоченный по тексту список индексов страниц gs без подряд идущих повторов. Если между страницами текста лежит вклейка, список это честно показывает. Свертка в «диапазон min–max» запрещена.

Конфликт verified Anchor (¬PgCoh) удерживает только заявление о странице этой цитаты: TextOnly при fb, иначе unverified_page. Остальные элементы единицы не затрагиваются. Ошибочный Anchor исправляется отзывом в Π (rva), после чего конфликт исчезает. В A1-r0 такой конфликт нарушал K6 и бессрочно удерживал всю единицу, хотя Anchor выбирает не генератор (A1R-10).

[Лемма 3.6] Пусть WF_K(M). Тогда:
- **L3.1, единственность:** для любого ev в M.E не больше одной записи с id = ev.
- **L3.2, функциональность локатора:** если e₁, e₂ ∈ M.E, e₁.rev = e₂.rev и [s, s+n) ⊆ [e_k.base, e_k.base+|e_k.txt|) для k = 1, 2, то slice(e₁.txt, s−e₁.base, n) = slice(e₂.txt, s−e₂.base, n).
- **L3.3, функциональность страницы (A1-r1: без WF_K):** PgCoh(M,Π,t,rev,fac,s,n) ∧ PagesRel(…, gs₁) ∧ PagesRel(…, gs₂) → gs₁ = gs₂.

[Лемма 3.7, L3.4 — якорь определения окна; A1-r1, A1R-03] Для любой e с |e.cl| ≤ e.base (K3), независимо от WF_K и от gate:
- |win(e)| = |e.cl| + |e.txt| + |e.cr| и hi(e) − lo(e) = |win(e)|;
- ∀ i < |e.cl|. win(e)[i] = e.cl[i];  ∀ i < |e.txt|. win(e)[|e.cl| + i] = e.txt[i];  ∀ i < |e.cr|. win(e)[|e.cl| + |e.txt| + i] = e.cr[i];
- ∀ i < |e.txt|. at(e, e.base + i) = Some e.txt[i];
- sot(e) ⟺ lo(e) = 0.

Лемма закрепляет смысл win, at, sot и тем самым позицию, в которой BoundaryOK опрашивает оракул.

[Лемма 3.8, согласие границ; A1-r1, A1R-08] Пусть WF_K(M), e, e′ ∈ M.E, e.rev = e′.rev, p = e.base + i и lo(e′) ≤ p ≤ hi(e′). Тогда BoundaryOK(e, i) → 𝒫.gbw(win(e′), sot(e′), eot(e′), p − lo(e′)) ≠ Some false. Схема: если граница установлена оракулом (Some true), применяется K7(c); если подтверждением, применяется K7(b). Решение о границе в абсолютной позиции не зависит от того, какую запись манифеста выбрал планировщик: окно, опровергающее границу, удерживает всю единицу. Мутант рецензента win(e) := e.txt ++ e.cr сохраняет T4 и T1′(e), но нарушает L3.4.

## 4. Границы графем и направление текста

[Опр. 4.1, оракул границ] Параметр 𝒫.gbw : Text × 𝔹 × 𝔹 × ℕ → Option 𝔹. Значение gbw(W, s, t, j) отвечает на вопрос, есть ли граница расширенного графемного кластера между W[j−1] и W[j] в окне W. Флаг s означает, что W начинается с начала текста (sot), флаг t — что W заканчивается его концом (eot). None означает, что окна недостаточно для решения.

Предполагаемая семантика ([Внешняя] FV-A17): для любой ревизии R и окна W = R[l, h) из gbw(W, l = 0, h = |R|, j) = Some v следует gb_U(R, l + j) = v. Здесь gb_U — функция границ UAX #29 закрепленной версии Unicode U.

[Опр. 4.2]
```text
bstat(e,i) для i ∈ [0, |e.txt|]:  пусть j := |e.cl| + i, p := e.base + i
  gbw(win(e), sot(e), eot(e), j) = Some true   ⇒ Yes
  gbw(win(e), sot(e), eot(e), j) = Some false  ⇒ No
  gbw(win(e), sot(e), eot(e), j) = None        ⇒ Yes, если p ∈ e.att;  иначе Unk
BoundaryOK(e,i) :⇔ gbw(win(e),sot(e),eot(e),|e.cl|+i) = Some true
                 ∨ (gbw(win(e),sot(e),eot(e),|e.cl|+i) = None ∧ e.base + i ∈ e.att)
```
Решение оракула имеет приоритет над подтверждением. Подтверждение используется, только когда окно не решает вопрос. По K7 подтверждение не противоречит оракулу ни в одном окне той же ревизии в M, а решения разных окон согласованы (A1-r1). Исход No дает причину bad_span, исход Unk — unverified_boundary.

**[Решение §8.8, версия Unicode]** Версия U закрепляется в схеме манифеста вместе с реализацией gbw. Выбор делается в spike P0-design (C6) по фактически используемой библиотеке. Смена U — новая версия схемы. Прежние единицы проверяются со своей U. Правила UAX #29 меняются между версиями (например, в Unicode 15.1 добавлено правило GB9c), поэтому решения о границах воспроизводимы только при закрепленной версии.

**[Решение §8.8, достаточный контекст; A1-4]** Контекст достаточен, когда gbw возвращает Some на нужной позиции. Это не фиксированное число скаляров:
- правила GB11 (эмодзи-последовательности с ZWJ), GB12/GB13 (пары региональных индикаторов) и GB9c (индийские конъюнкты) требуют неограниченного просмотра назад;
- для арабской графики решающие правила локальны: GB9 (× Extend — харакаты U+064B–U+0652, U+0670) и GB9b (Prepend × — U+0600–U+0605, U+06DD).

Если на краю фрагмента нет контекста (cl = ⟨⟩) и нет sot, корректный оракул возвращает Some только тогда, когда решение не зависит от предыдущего скаляра. Пример — граница перед символом класса Control, кроме LF (GB5; для LF мешает GB3 CR × LF). В остальных случаях он возвращает None. Без подтверждения это дает Withheld(unverified_boundary). Подтверждение att выдает доверенный компонент acquisition, который видел полную ревизию (FV-A4). Управляющие символы направления (U+202A–U+202E, U+2066–U+2069) и метки U+200E, U+200F, U+061C имеют General_Category = Cf. По определению UAX #29 они относятся к классу Control (GB4/GB5), поэтому граница рядом с ними всегда есть. Это проверяется по таблицам выбранной версии в spike.

**[Решение §8.8, bidi; A1-4; AV-08]**
1. Управляющие символы направления исходника сохраняются в Q без изменений и не дают bad_span.
2. Каждый Q отображается отдельным блоком: собственным абзацем или абзацами алгоритма UAX #9. В view Q-блок несет iso = Block (§12). В E0 Q никогда не встраивается в абзац другого текста.
3. Обоснование по UAX #9. Встроенная изоляция FSI…PDI недостаточна для произвольного текста:
   - по BD9 непарный PDI внутри цитаты становится парой внешнего FSI и досрочно завершает изоляцию;
   - непарный инициатор изоляции внутри цитаты забирает себе внешний PDI, и изоляция тянется до конца абзаца;
   - разделитель абзаца (Bidi_Class = B) завершает все вложения и изоляции (X8).

   Вложения и переопределения (LRE, RLE, LRO, RLO) внутри парной изоляции закрываются ее PDI (X6a). Непарный PDF не снимает запись изоляции со стека (X7). Следовательно, встроенная изоляция безопасна тогда и только тогда, когда inline_safe(x). Блочная изоляция безопасна для любого x.
4. Неуравновешенные символы влияют только на отображение самой цитаты, как и в исходнике. Сокращать или «чинить» их запрещено: это нарушило бы α.
5. Не утверждается визуальное тождество Q с отображением тех же скаляров в контексте исходника:
   - вложение, открытое в исходнике до начала цитаты, в Q не входит;
   - контекстные формы арабских букв на краях среза меняются, потому что граница графемы не совпадает с границей слова или соединения.

   Это свойства отображения (FV-A10), не α. Ограничение фиксируется тестами ([A1_ANALYSIS §7](A1_ANALYSIS.md#7-каталог-отрицательных-и-конфликтных-тестов)).
6. Целевой текст T — недоверенный вывод модели (I7), требования α к нему нет. Поэтому для T запрет обоснован: сегмент, у которого bidi_ctrl(g.tgt), дает bad_segmentation. Иначе вложения, переопределения и изоляции позволяют визуально переупорядочить или скрыть часть перевода (класс атак Trojan Source). Метки U+200E, U+200F и U+061C допустимы. Каждый T-блок, как и Q-блок, отображается отдельным bidi-блоком (A1-F20).

[Опр. 4.3]
```text
δ(x) := +1 при x ∈ {U+2066, U+2067, U+2068};  −1 при x = U+2069;  0 иначе
isolate_balanced(x) :⇔ (∀ префикса y ⊑ x. Σ δ(y) ≥ 0) ∧ Σ δ(x) = 0
has_B(x) :⇔ ∃ i. x[i] ∈ {U+000A, U+000D, U+001C, U+001D, U+001E, U+0085, U+2029}
inline_safe(x) :⇔ isolate_balanced(x) ∧ ¬has_B(x)
bidi_ctrl(x) :⇔ ∃ i. x[i] ∈ [U+202A, U+202E] ∪ [U+2066, U+2069]
```
Утверждение «inline_safe(x) ⇒ у обертки FSI x PDI внешний FSI сопряжен с последним PDI и все вложения x закрыты внутри» относится к UAX #9, а не к модели. Схема: при счетчике BD9, равном 1 + Σδ(префикс) ≥ 1, внутри x пары нет; X6a закрывает вложения. Утверждение проверяется тестами против эталонной реализации в spike C6. В E0 inline_safe — информационное поле Q-блока для будущих уровней.

## 5. Политика Π

**[Решение §8.5; AV-10]** Π — конечные данные первого порядка с тотальным evaluator. Unknown приводит к запрету. Свежесть задается через issued_at и Δ, время t берется от доверенных часов границы gate. Отзыв — данные внутри Π.

[Опр. 5.1]
```text
Policy Π := ⟨ pid : PolicyId, iss : Time, Δ : ℕ, rules : list Rule
            , rvb : list (BasisId × Time)      -- отзыв основания с момента
            , rvo : list (RevId × Time)        -- отзыв объекта с момента
            , rve : list (EvId × Time)         -- отзыв записи свидетельства с момента (A1-r1, A1R-10)
            , rva : list (AnchorId × Time)     -- отзыв Anchor с момента (A1-r1, A1R-10)
            , auth : list AuthEntry ⟩          -- реестр рецензентов (E0b, §14); E0a не читает
Rule ρ := ⟨ rid, eff ∈ {Allow, Deny}, subj obj ter pur : Pat, op : Op, basis : BasisId
          , from until : Time ⟩
Pat := Any | OneOf(list ℕ);   m(Any,v) := true;  m(OneOf l, v) := v ∈ l
Op  := citation | translation | external_model | ocr | acquisition | storage | index
     | discovery | remote_view | export | log | debug | cache | offline       -- закрытое перечисление
Req q := ⟨ subj, obj : RevId, op : Op, ter, pur, t : Time ⟩
```
Объект операции в E0 — TextRevision. Юридический смысл территорий и назначений не определяется (D05 открыто). Достоверность заявленных ter и pur — внешняя предпосылка (FV-A7).

[Опр. 5.2, декларативная семантика]
```text
matches(ρ,q)   :⇔ m(ρ.subj,q.subj) ∧ m(ρ.obj,q.obj) ∧ ρ.op = q.op ∧ m(ρ.ter,q.ter) ∧ m(ρ.pur,q.pur)
active(ρ,t)    :⇔ ρ.from ≤ t < ρ.until
RevB(Π,b,t)    :⇔ ∃ τ. (b,τ) ∈ Π.rvb ∧ τ ≤ t
RevO(Π,o,t)    :⇔ ∃ τ. (o,τ) ∈ Π.rvo ∧ τ ≤ t
RevE(Π,ev,t)   :⇔ ∃ τ. (ev,τ) ∈ Π.rve ∧ τ ≤ t        RevA(Π,aid,t) :⇔ ∃ τ. (aid,τ) ∈ Π.rva ∧ τ ≤ t
LiveAllow(Π,ρ,q) :⇔ ρ ∈ Π.rules ∧ ρ.eff = Allow ∧ matches(ρ,q) ∧ active(ρ,q.t) ∧ ¬RevB(Π,ρ.basis,q.t)
LiveDeny(Π,ρ,q)  :⇔ ρ ∈ Π.rules ∧ ρ.eff = Deny  ∧ matches(ρ,q) ∧ active(ρ,q.t)
Permitted(Π,q) :⇔ ¬RevO(Π,q.obj,q.t) ∧ (∃ ρ. LiveAllow(Π,ρ,q)) ∧ ¬(∃ ρ. LiveDeny(Π,ρ,q))
Fresh(Π,t)     :⇔ Π.iss ≤ t < Π.iss + Π.Δ
```
Комбинирование — deny-overrides. Отзыв основания снимает только Allow. Deny-правило действует независимо от своего основания: это безопасный выбор. При t < Π.iss политика «из будущего» относительно доверенных часов несвежа, и выпуск закрыт.

[Опр. 5.3, evaluator]
```text
eval(Π,q) := Deny(revoked)  если RevO(Π,q.obj,q.t)
           | Deny(rule)     иначе если ∃ ρ. LiveDeny(Π,ρ,q)
           | Allow          иначе если ∃ ρ. LiveAllow(Π,ρ,q)
           | Deny(revoked)  иначе если ∃ ρ ∈ Π.rules. ρ.eff = Allow ∧ matches ∧ active ∧ RevB(Π,ρ.basis,q.t)
           | Unknown        иначе
```

[Опр. 5.4, срок решения]
```text
Chg(Π,q) := { ρ.from, ρ.until | ρ ∈ Π.rules, matches(ρ,q) }
          ∪ { τ | (b,τ) ∈ Π.rvb, ∃ ρ ∈ Π.rules. matches(ρ,q) ∧ ρ.basis = b }
          ∪ { τ | (q.obj,τ) ∈ Π.rvo }
lease(Π,q) := min( {Π.iss + Π.Δ} ∪ { b ∈ Chg(Π,q) | b > q.t } )
ChgK(Π,ev,as) := { τ | (ev,τ) ∈ Π.rve } ∪ { τ | (a,τ) ∈ Π.rva, a ∈ as }       -- A1-r1, A1R-10
leaseQ(Π,q,ev,as) := min( {lease(Π,q)} ∪ { b ∈ ChgK(Π,ev,as) | b > q.t } )
LeaseQOK(Π,q,ev,as,v) :⇔ ∃ v₀. LeaseOK(Π,q,v₀) ∧ v ≤ v₀ ∧ (∀ b ∈ ChgK(Π,ev,as). b > q.t → v ≤ b)
                        ∧ (v = v₀ ∨ (v ∈ ChgK(Π,ev,as) ∧ v > q.t))
LeaseOK(Π,q,v) :⇔ v ≤ Π.iss + Π.Δ ∧ (∀ b ∈ Chg(Π,q). b > q.t → v ≤ b)
                ∧ (v = Π.iss + Π.Δ ∨ (v ∈ Chg(Π,q) ∧ v > q.t))
WF_Π(Π) :⇔ NoDup(map rid Π.rules) ∧ Π.Δ ≥ 1 ∧ (∀ ρ ∈ Π.rules. ρ.from < ρ.until) ∧ bounded ∧ bounded(Π.iss + Π.Δ)   -- последнее: A1-r1, A1R-16
```
Реестр Π.auth в WF_Π не проверяется: его корректность проверяется поэлементно в E0b (§14). Иначе нарушилась бы консервативность E0b ([A1_ANALYSIS](A1_ANALYSIS.md#3-найденные-разрывы-и-расхождения-с-v02), A1-F15).

[Лемма 5.5]
- **L5.1:** eval(Π,q) = Allow ⟺ Permitted(Π,q).
- **L5.2, устойчивость:** если Fresh(Π,t), то для всех t′ ∈ [t, lease(Π,q[t])) выполнено Fresh(Π,t′), eval(Π,q[t′]) = eval(Π,q[t]) и lease(Π,q[t′]) = lease(Π,q[t]). Здесь q[t] — запрос q со временем t.
- **L5.3:** LeaseOK(Π,q,v) ⟺ v = lease(Π,q).
- **L5.4:** wf_Π(Π) = true ⟺ WF_Π(Π).

Схема L5.2: active, RevB и RevO — ступенчатые функции t с точками смены в Chg. На [t, lease) точек смены нет.

Свежесть Π до момента подписи и выпуска обеспечивается повторным вычислением при подписи (§16.2) и поэлементным сроком vu (§16.3). Отзыв, опубликованный в новой ревизии Π′, вступает в силу не позже срока свежести прежней ревизии (FV-A8).

## 6. Контекст запроса

[Опр. 6.1]
```text
Context c := ⟨ subj : SubjId, ter : TerrId, pur : PurpId, loc : Lang, sel : Option RevId ⟩
WF_c(c) :⇔ bounded
```
- subj аутентифицируется на границе API (система).
- ter и pur — заявленные входы (FV-A7).
- loc влияет только на локализацию меток UI, не на view.
- sel — выбранная пользователем TextRevision. Цитата из другой ревизии удерживается.
- Смысл контекста (школа, эпоха, условие) в E0 не формализуется.

## 7. Недоверенный вход: skeleton и T payload

**[A1-3; AV-05]** Вход от оркестратора — пара байтовых строк, которые декодируются раздельно.

[Опр. 7.1]
```text
RawUnit u := ⟨ sb : Bytes, pay : list (PropId × Bytes) ⟩
𝒫.dec_sk : Bytes → Option Sk          𝒫.dec_tp : Bytes → Option TP
Sk    := ⟨ uid : UnitId, items : list SItem ⟩
SItem := SQ⟨pid, ev, off, len, preq : Option ⟨fac : FacId, fb : 𝔹⟩⟩
       | ST⟨pid, qref : PropId⟩
       | SX⟨pid, tag : ℕ, body : Bytes⟩   -- элемент неизвестного вида (в т.ч. будущие N/F/I); тело сохраняется (A1R-14)
kind(SQ…) := KQ;  kind(ST⟨_,r⟩) := KT r;  kind(SX⟨_,g,_⟩) := KX g
-- обрамление элемента skeleton (§15): ⟨tag, pid, body : Bytes⟩; для известных тегов body — enc полей элемента
TP := ⟨ proc : RecId, tlang : Lang ⟩

WF_unit(sk) :⇔ NoDup(map pid sk.items) ∧ |sk.items| ≤ N_max ∧ bounded
             ∧ ∀ i. sk.items[i] = ST⟨_, r⟩ → ∃ j < i. ∃ ev off len preq. sk.items[j] = SQ⟨r, ev, off, len, preq⟩
```
N_max — константа схемы. Skeleton содержит идентификатор единицы, идентификаторы, виды, диапазоны и запросы страниц элементов, ссылки T на Q-основу и порядок. T payload содержит ссылку на запись обработки PEP и целевой язык.

Текст перевода не берется из payload: gate получает его из ответа, записанного PEP (§8). У генератора нет поля, через которое его текст попал бы в Q или T. В обоих случаях он влияет только через наблюдаемый ответ модели.

**[Решение 7.2]**
- Ошибка декодирования skeleton отклоняет всю единицу.
- Ошибка payload удерживает только свой T.
- Неизвестный вид дает поэлементный Withheld(unsupported_type).
- Проверки уровня единицы читают только (M, Π, c, t, sk). Они не читают pay, O, H и Rv. На этом держится T7.

## 8. Записи обработки PEP и история политик

**[Решение §8.6; A1-1; AV-01]**

[Опр. 8.1]
```text
Record r := ⟨ rid : RecId, op : Op, subj, obj : RevId, ter, pur
            , aoff : ℕ, len : ℕ           -- абсолютный диапазон obj, который PEP сам вставил в запрос
            , tlang : Lang, gl : Option Digest
            , prov : ProvId, mver : ModelVer   -- наблюдаемые PEP, не со слов генератора (I11)
            , reqd : Digest, resp : Bytes      -- дайджест запроса; байты фактически полученного ответа
            , top : Time, ppid : PolicyId ⟩    -- момент операции; ревизия политики решения
O : list Record     -- доверенный вход: записи PEP, полученные gate по rid
H : list Policy     -- доверенный вход: исторические ревизии Π, полученные по ppid
```

[Опр. 8.2, проверка записи — проверять, а не доверять]
```text
RecBind(r,c,q,t) :⇔ r.op = external_model ∧ r.subj = c.subj ∧ r.ter = c.ter ∧ r.pur = c.pur
                  ∧ r.obj = q.rev ∧ (r.aoff, r.len) = (q.aoff, q.len) ∧ r.top ≤ t
RecPol(H,r)      :⇔ ∃ Πo. count(H, r.ppid) = 1 ∧ Πo ∈ H ∧ Πo.pid = r.ppid ∧ WF_Π(Πo)
                  ∧ Fresh(Πo, r.top) ∧ Permitted(Πo, ⟨r.subj, r.obj, external_model, r.ter, r.pur, r.top⟩)
RecOK(H,r,c,q,t) :⇔ RecBind(r,c,q,t) ∧ RecPol(H,r)
```
Gate заново проверяет решение PEP по ревизии политики, действовавшей в момент операции. Поле «разрешено» в самой записи не используется. Отклоняются:
- запись без действительного разрешения: Permitted ложно при top;
- запись с чужим решением: другой субъект, территория, назначение, объект или диапазон;
- запись с истекшим решением: ¬Fresh(Πo, top);
- запись «из будущего»: top > t.

Право показать перевод проверяется отдельно, по текущей Π в момент t. Равенство субъекта — консервативный выбор: в E0 запись обработки не используется повторно между субъектами. Межпользовательский кэш перевода требует будущего явного правила.

Аутентичность и полнота записей, а также посредничество PEP для всех защищенных операций — обязательство системы (§16.4, FV-A14).

## 9. Выход gate

[Опр. 9.1]
```text
QuoteOut q := ⟨ pid, txt : Text, ev, off, len, rev, obj, orig
              , aoff : ℕ                  -- абсолютное смещение в rev; длина = len
              , kid : Digest, ppid : PolicyId, page : PageSt, vu : Time ⟩
PageSt := NoClaim | Verified⟨fac, pages : list PageIdx, anchors : list AnchorId⟩ | TextOnly⟨fac⟩
Seg    := ⟨ off : ℕ, len : ℕ, tgt : Text ⟩          -- off/len относительно диапазона Q
TransOut τ := ⟨ pid, qref, rev, aoff, len, tlang, segs : list Seg, st : TSt
              , rid : RecId, prov, mver, gl, vu : Time ⟩
TSt_a := Unreviewed                                  -- E0a
TSt_b := Unreviewed | Reviewed⟨list (ProtoId × ReportId)⟩   -- E0b
Decision d := DQ q | DT τ | DW ω       (ω ∈ Reason)
Kind κ := KQ | KT PropId | KX ℕ ;   Item := ⟨ pid, κ, d ⟩
Unit U := UnitOk⟨h, items : list Item⟩ | UnitW⟨ω⟩ ;   h := ⟨ uid, kid, ppid, c, t ⟩
Allowed(d) :⇔ d = DQ _ ∨ d = DT _ ;   is_fact(d) :⇔ d = DQ _
```
- Конструкторов N, F, I или свободного текста нет.
- DW несет только ω.
- Структурный статус Q (σ = pass) выражен самим конструктором DQ.
- Метка «найденный фрагмент» добавляется в view (AV-07).
- Связывание T в смысле FORMAL_MODEL («bound proposal digest») обеспечивают rid и ответ записи. Дайджест единицы (§15) связывает все элементы и их порядок.
- Кандидаты discovery в единицу выпуска не входят. API может передать их отдельным явно помеченным каналом вне доказательного ответа.

[Опр. 9.2, закрытое перечисление Reason и соответствие классам FORMAL_MODEL §3]

| Уровень | Reason | Класс FORMAL_MODEL |
|---|---|---|
| единица | malformed_unit | malformed |
| единица | invalid_snapshot | integrity |
| единица | invalid_policy | malformed |
| единица | stale_policy | expired |
| единица | invalid_context | missing_context |
| единица | invalid_unit | malformed / ambiguous |
| Q | missing_entry | missing |
| Q | evidence_revoked (A1-r1) | revoked |
| Q | bad_span (пустой, выход за границу, разрез кластера) | bad_span |
| Q | unverified_boundary (недостаточный контекст) | bad_span |
| Q | context_mismatch | missing_context |
| Q, T | permission_denied, permission_unknown | permission |
| Q, T | permission_revoked | revoked |
| Q | unverified_page | unverified_page |
| X | unsupported_type | unsupported_type |
| T | missing_basis, missing_payload, missing_record | missing |
| T | ambiguous_payload, ambiguous_record | ambiguous |
| T | malformed_payload, malformed_response, bad_segmentation | malformed |
| T | record_mismatch | integrity |
| T | invalid_record | permission / expired |
| T (E0b) | review_negative | новое |
| T (E0b) | review_ambiguous_authority (A1-r1, A1R-12) | новое |

Класс invalid_review в E0b не возникает. Отчеты получает сам gate из доверенного хранилища (§14), а недействительные отчеты не учитываются: они не могут дать статус reviewed. Подробнее — §14.2.

## 10. Функция допуска gate_a

[Опр. 10.1] `lookup(M,ev)` — первая запись e ∈ M.E с e.id = ev, если она есть. При WF_K единственная (L3.1).

[Опр. 10.2, admitQ] Для s = SQ⟨pid, ev, off, len, preq⟩ шаги выполняются строго по порядку. Порядок определяет причину отказа, но не безопасность.
```text
QS1  e ← lookup(M,ev);                         None ⇒ DW missing_entry
     RevE(Π, e.id, t)                          ⇒ DW evidence_revoked        -- A1-r1, A1R-10
QS2  len = 0 ∨ off + len > |e.txt|            ⇒ DW bad_span
QS3  No ∈ {bstat(e,off), bstat(e,off+len)}    ⇒ DW bad_span
     Unk ∈ {bstat(e,off), bstat(e,off+len)}   ⇒ DW unverified_boundary
QS4  c.sel = Some r ∧ r ≠ e.rev               ⇒ DW context_mismatch
QS5  rq := ⟨c.subj, e.rev, citation, c.ter, c.pur, t⟩
     eval(Π,rq) = Deny(revoked) ⇒ DW permission_revoked ; Deny(rule) ⇒ DW permission_denied
     eval(Π,rq) = Unknown ⇒ DW permission_unknown
QS6  pg := NoClaim, если preq = None;  при preq = Some⟨fac,fb⟩:
       cover(M,Π,t,e.rev,fac,e.base+off,len) = Some⟨gs,as⟩ ⇒ pg := Verified⟨fac,gs,as⟩
       cover(…) = None ∧ fb ⇒ pg := TextOnly⟨fac⟩ ;   cover(…) = None ∧ ¬fb ⇒ DW unverified_page
QS7  DQ ⟨pid, slice(e.txt,off,len), ev, off, len, e.rev, e.obj, e.orig, e.base+off,
         𝒫.kid(M), Π.pid, pg, leaseQ(Π, rq, e.id, as_Q)⟩
     as_Q := Used(M,Π,t,e.rev,fac,e.base+off,len) при preq = Some⟨fac,_⟩;  as_Q := ⟨⟩ при preq = None
```
`cover(M,Π,t,rev,fac,s,n)` берет As — verified и не отозванные к t Anchor из M.A для (rev, fac), пересекающие [s, s+n). Если As покрывает каждую позицию диапазона и согласован (PgCoh), cover возвращает Some⟨compress⟨страница первого покрывающего a ∈ As для p⟩_{p∈[s,s+n)}, sort(map aid As)⟩, иначе None. Реализация может вычислять это сортировкой As; спецификация экстенсиональна.

[Опр. 10.3, admitT] Для s = ST⟨pid, qref⟩. QR — список решений Q-элементов единицы.
```text
TS1  QR(qref) = DQ q, иначе                                 DW missing_basis
TS2  bs := ⟨b | (p,b) ∈ u.pay, p = pid⟩;  ⟨⟩ ⇒ DW missing_payload;  |bs| ≥ 2 ⇒ DW ambiguous_payload
TS3  𝒫.dec_tp(b) = Some p, иначе                            DW malformed_payload
TS4  rs := ⟨r ∈ O | r.rid = p.proc⟩;  ⟨⟩ ⇒ DW missing_record;  |rs| ≥ 2 ⇒ DW ambiguous_record
TS5  ¬RecBind(r,c,q,t) ∨ r.tlang ≠ p.tlang                 ⇒ DW record_mismatch
     ¬RecPol(H,r)                                           ⇒ DW invalid_record
TS6  𝒫.parseT(r.resp) = Some gs, иначе                      DW malformed_response
TS7  e := lookup(M,q.ev);  ¬part(gs,q.len) ∨ ∃ g ∈ gs. (bstat(e,q.off+g.off) ≠ Yes ∨ g.tgt = ⟨⟩ ∨ ¬valid(g.tgt) ∨ bidi_ctrl(g.tgt))
                                                            ⇒ DW bad_segmentation
TS8  rqT := ⟨c.subj, q.rev, translation, c.ter, c.pur, t⟩;  eval(Π,rqT) ≠ Allow ⇒ DW permission_* (как QS5)
TS9  DT ⟨pid, qref, q.rev, q.aoff, q.len, r.tlang, gs, Unreviewed, r.rid, r.prov, r.mver, r.gl,
         min(lease(Π,rqT), q.vu)⟩
part(gs,n) := gs ≠ ⟨⟩ ∧ gs[0].off = 0 ∧ (∀ k < |gs|−1. gs[k].off + gs[k].len = gs[k+1].off)
            ∧ (∀ g ∈ gs. g.len ≥ 1) ∧ last(gs).off + last(gs).len = n
```
Требования непустого целевого текста, графемных границ сегментов (A1-F10) и отсутствия управляющих символов направления в целевом тексте (A1-F20) — дополнения A1. Пустой сегмент структурно равен пропуску оригинала, а разрезанный кластер дает ложную подсветку. 𝒫.parseT — детерминированный разбор ответа провайдера в формате, закрепленном схемой. Безопасность от его корректности не зависит, потому что результат проверяется структурно. Смысл «T — наблюдаемый вывод модели» от нее зависит (§17).

[Опр. 10.4, gate_a] Env := ⟨M, Π, H, O, c, t⟩.
```text
gate_a(𝒫; Env; u) :=
 G1  sk ← 𝒫.dec_sk(u.sb);   None ⇒ UnitW malformed_unit
 G2  ¬wf_K(M)  ⇒ UnitW invalid_snapshot        G3  ¬wf_Π(Π) ⇒ UnitW invalid_policy
 G4  ¬fresh(Π,t) ⇒ UnitW stale_policy          G5  ¬wf_c(c) ⇒ UnitW invalid_context
 G6  ¬wf_unit(sk) ⇒ UnitW invalid_unit
 G7  QR := ⟨ (pid s, admitQ(M,Π,c,t,s)) | s ∈ sk.items, s = SQ… ⟩
 G8  items := ⟨ ⟨pid s, kind s, dec(s)⟩ | s ∈ sk.items ⟩,
       dec(SQ…) := QR(pid s);  dec(ST…) := admitT(Env, u.pay, QR, s);  dec(SX…) := DW unsupported_type
 G9  UnitOk ⟨ ⟨sk.uid, 𝒫.kid(M), Π.pid, c, t⟩, items ⟩
```
Функция тотальна и детерминирована, побочных эффектов нет. G2–G6 зависят только от (M, Π, c, t, sk).

## 11. Независимый предикат допустимости

**[A1-5; AV-12]** Правило независимости. Предикаты этого раздела используют только:
- проекции данных;
- общие функции над списками и числами: `take`, `drop`, `++`, `length`, `count`, `In`, `map`, индексация, `sort`, `sort_uniq`, `compress`, `min`, арифметика ℕ;
- общие вспомогательные определения спецификации, которые использует и gate: kind, pid (§7); win, sot, eot, lo, hi, at (§3); m (§5); в E0b — canonT (§14). Они входят в спецификационный TCB (§17.3). Их ошибка одинаково попадает в gate и в предикат, поэтому они закреплены отдельными леммами-якорями, не зависящими от gate (L3.4, BIND, явные конструкторы в T1′ и T5(c); A1R-03);
- параметры 𝒫;
- декларативные предикаты: WF_K, WF_Π, WF_c, WF_unit, Fresh, Permitted, LeaseOK, BoundaryOK, PageAt, Covered, PagesRel, Used, Partition, RecBind, RecPol.

Они **не используют** lookup, bstat, eval, cover, part, lease, slice, admitQ, admitT, gate_a и булевы wf_*. Связь с gate проходит только через леммы рефлексии (§13.5). Содержательная работа доказательства T4 находится в тех из них, где предикат отличен от алгоритма: L5.1 (Permitted и eval), L10.1 (Partition и part), L10.2 (Covered, PagesRel, Used и cover), L5.3 (LeaseOK и lease), разложение AQ3 и slice. Леммы L4.1 и L8.1 определительны: BoundaryOK и bstat = Yes — одна формула. Различающая сила T4 для границ держится на определениях §3–§4 (закрепленных L3.4) и на FV-A17. Без этого правила T4 вырождается в тавтологию ([A1_ANALYSIS §4.2](A1_ANALYSIS.md#42-t4)).

[Опр. 11.1]
```text
AdmUnit(M,Π,c,t,sk) :⇔ WF_K(M) ∧ WF_Π(Π) ∧ Fresh(Π,t) ∧ WF_c(c) ∧ WF_unit(sk)

AdmQ(M,Π,c,t, s, q) := False, если s не имеет вида SQ…          -- A1-r1, A1R-03
AdmQ(M,Π,c,t, SQ⟨pid,ev,off,len,preq⟩, q) :⇔ ∃ e.
 (AQ1) e ∈ M.E ∧ e.id = ev ∧ (∀ e′ ∈ M.E. e′.id = ev → e′ = e) ∧ ¬RevE(Π, ev, t)
 (AQ2) 1 ≤ len ∧ off + len ≤ |e.txt|
 (AQ3) ∃ y z. e.txt = y ++ q.txt ++ z ∧ |y| = off ∧ |q.txt| = len
 (AQ4) BoundaryOK(e,off) ∧ BoundaryOK(e,off+len)
 (AQ5) c.sel = None ∨ c.sel = Some e.rev
 (AQ6) Permitted(Π, rq),  rq := ⟨c.subj, e.rev, citation, c.ter, c.pur, t⟩
 (AQ7) q.pid = pid ∧ q.ev = ev ∧ q.off = off ∧ q.len = len ∧ q.rev = e.rev ∧ q.obj = e.obj
      ∧ q.orig = e.orig ∧ q.aoff = e.base + off ∧ q.kid = 𝒫.kid(M) ∧ q.ppid = Π.pid
 (AQ8) PageOK(M, Π, t, preq, e.rev, q.aoff, len, q.page)
 (AQ9) LeaseQOK(Π, rq, ev, asQ, q.vu),  asQ := Used(M,Π,t,e.rev,fac,q.aoff,len) при preq = Some⟨fac,_⟩, иначе ⟨⟩

PageOK(M, Π, t, None, rev, s, n, pg)          :⇔ pg = NoClaim
PageOK(M, Π, t, Some⟨fac,fb⟩, rev, s, n, pg)  :⇔   пусть C :⇔ Covered(M,Π,t,rev,fac,s,n) ∧ PgCoh(M,Π,t,rev,fac,s,n)
   (pg = Verified⟨fac,gs,as⟩ ∧ C ∧ PagesRel(M,Π,t,rev,fac,s,n,gs) ∧ as = Used(M,Π,t,rev,fac,s,n))
 ∨ (pg = TextOnly⟨fac⟩ ∧ fb = true ∧ ¬C)

Partition(gs,n) :⇔ (∀ g ∈ gs. g.len ≥ 1 ∧ g.off + g.len ≤ n)
                 ∧ (∀ p < n. ∃! k < |gs|. p ∈ [gs[k].off, gs[k].off + gs[k].len))
                 ∧ (∀ k < |gs|−1. gs[k].off < gs[k+1].off) ∧ gs ≠ ⟨⟩

AdmT_a(Env, pay, items, i, s, τ) := False, если s не имеет вида ST…   -- A1-r1, A1R-03
AdmT_a(Env, pay, items, i, ST⟨pid,qref⟩, τ) :⇔ ∃ j q b p r e vT.
 (AT1) j < i ∧ items[j] = ⟨qref, KQ, DQ q⟩
 (AT2) count(pay, pid) = 1 ∧ (pid,b) ∈ pay ∧ 𝒫.dec_tp(b) = Some p
 (AT3) count(O, p.proc) = 1 ∧ r ∈ O ∧ r.rid = p.proc
 (AT4) RecOK(H,r,c,q,t) ∧ r.tlang = p.tlang
 (AT5) 𝒫.parseT(r.resp) = Some τ.segs
 (AT6) Partition(τ.segs, q.len) ∧ e ∈ M.E ∧ e.id = q.ev
      ∧ ∀ g ∈ τ.segs. BoundaryOK(e, q.off + g.off) ∧ g.tgt ≠ ⟨⟩ ∧ valid(g.tgt) ∧ ¬bidi_ctrl(g.tgt)
 (AT7) Permitted(Π, rqT) ∧ LeaseOK(Π, rqT, vT),  rqT := ⟨c.subj, q.rev, translation, c.ter, c.pur, t⟩
 (AT8) τ = ⟨pid, qref, q.rev, q.aoff, q.len, r.tlang, τ.segs, Unreviewed, r.rid, r.prov, r.mver, r.gl, min(vT, q.vu)⟩

Admissible_a(𝒫; Env; u; U) :⇔ ∀ h items. U = UnitOk⟨h,items⟩ → ∃ sk.
   𝒫.dec_sk(u.sb) = Some sk ∧ AdmUnit(M,Π,c,t,sk) ∧ h = ⟨sk.uid, 𝒫.kid(M), Π.pid, c, t⟩
 ∧ map (λ i. (i.pid, i.κ)) items = map (λ s. (pid s, kind s)) sk.items
 ∧ ∀ i < |items|.
     (items[i].d = DQ q → AdmQ(M,Π,c,t, sk.items[i], q))
   ∧ (items[i].d = DT τ → AdmT_a(Env, u.pay, items, i, sk.items[i], τ))
   ∧ (sk.items[i] = SX… → items[i].d = DW unsupported_type)
```

[Лемма 11.2, функциональность] AdmQ(…, s, q₁) ∧ AdmQ(…, s, q₂) → q₁ = q₂. Аналогично для AdmT_a при одинаковых входах. Опирается на единственность записи в AQ1, L3.3, L5.3 и единственность разложения в AQ3. В A1-r0 нужна была гипотеза WF_K (A1R-17); в A1-r1 согласованность страниц входит в PageOK (PgCoh), и гипотеза не нужна.

Следствие: вместе с T4 это значит, что выход gate для каждого Q- и T-элемента — единственный допустимый объект. Предикат не слабее самого выхода.

## 12. Проекции hi_Q и view

[Опр. 12.1, высокоцелостная проекция]
```text
hiQ(UnitW ω)            := HW ω
hiQ(UnitOk⟨h, items⟩)   := HOk ⟨h, map hi items⟩
hi⟨pid, KQ, d⟩     := ⟨pid, KQ, Some d⟩       -- полное решение Q: срез, локаторы, страница, vu или причина
hi⟨pid, KT r, d⟩   := ⟨pid, KT r, None⟩       -- позиция и Q-основа T; решение T стерто
hi⟨pid, KX g, d⟩   := ⟨pid, KX g, Some d⟩
```
Проекция hi_Q включает:
- заголовок h;
- порядок элементов;
- все решения Q, в том числе причины их удержания и поэлементный срок vu;
- позиции T и ссылки на их основу.

Не входят: решения T (DT/DW), дайджест единицы, подпись, конверт. Отдельной «основы T» вне Q-элементов нет: T ссылается на Q-элемент той же единицы (qref), поэтому FORMAL_MODEL-требование «включая Q-основы T» выполняется автоматически.

[Опр. 12.2, наблюдаемая семантика view; Решение §8.8; AV-11]
```text
Block := QB⟨pid, txt, rev, obj, orig, aoff, len, page, vu, label := FoundFragment, iso := Block, inl : 𝔹⟩
       | TB⟨pid, qref, tlang, segs, label : TLabel, prov, mver, gl, vu, iso := Block⟩
       | WB⟨pid : Option PropId, κ : Option Kind, ω⟩
       | XB⟨pid : PropId, κ : Kind⟩                                  -- «срок истек» (view_t; A1-r1, A1R-11)
TLabel := MachineUnreviewed | ReviewedBy⟨list ProtoId⟩          -- второй — только E0b
Group  := ⟨ head : Block, tail : list Block ⟩

view(UnitW ω) := ⟨None, ⟨ ⟨WB⟨None,None,ω⟩, ⟨⟩⟩ ⟩⟩
view(UnitOk⟨h,items⟩) := ⟨Some h, ⟨ ⟨blk(i), ⟨blk(j) | j ∈ items, j.κ = KT i.pid⟩⟩ | i ∈ items, i.κ ∈ {KQ, KX _} ⟩⟩
blk(i) := QB(q),                       если i.d = DQ q
        | TB(τ),                       если i.d = DT τ
        | WB⟨Some i.pid, Some i.κ, ω⟩,  если i.d = DW ω          -- тотальна на Decision (A1R-17)
QB(q)  := ⟨q.pid, q.txt, q.rev, q.obj, q.orig, q.aoff, q.len, q.page, q.vu, FoundFragment, Block, inline_safe(q.txt)⟩
TB(τ)  := ⟨τ.pid, τ.qref, τ.tlang, τ.segs, lab(τ.st), τ.prov, τ.mver, τ.gl, τ.vu, Block⟩
lab(Unreviewed) := MachineUnreviewed ;   lab(Reviewed V) := ReviewedBy(map fst V)
flat(⟨_, G⟩) := concat ⟨ g.head :: g.tail | g ∈ G ⟩

view_t(U, t_d) := view(U), в котором каждый блок QB или TB с vu ≤ t_d заменен на XB⟨pid, κ⟩ своего элемента
                  -- отображение в момент показа t_d по часам клиента (FV-A8; A1-r1, A1R-11)
```
Требования к отображению — тесты, а не теоремы (FV-A10):
- тип блока озвучивается экранным диктором до содержания;
- скаляры QB показываются без нормализации, каждый QB — отдельным bidi-блоком;
- TB показывается только внутри своей группы, после ее головы;
- WB показывается локализованной меткой ω;
- в момент t_d показывается view_t(U, t_d): элемент с истекшим сроком заменяется блоком «срок истек» и не исчезает молча (§16.3). Поля orig (QB) и gl (TB) дают наблюдаемое происхождение записи и глоссария (I6, I11; A1-r1, A1R-11).

Метка FoundFragment означает «найденный фрагмент». Утверждения о релевантности или поддержке она не содержит (AV-07).

## 13. Теоремы E0a

Все утверждения — для всех 𝒫, Env = ⟨M,Π,H,O,c,t⟩ и u. Других гипотез нет, кроме явно указанных в NV. В каждой теореме U := gate_a(𝒫; Env; u). Отрицательные следствия, схемы доказательств и мутанты приведены в [A1_ANALYSIS §4](A1_ANALYSIS.md#4-анализ-теорем).

### 13.1. T1′ — целостность цитаты

[Теорема T1′] Пусть U = UnitOk⟨h, items⟩ и items[i] = ⟨pid, κ, DQ q⟩. Тогда κ = KQ, существует sk с 𝒫.dec_sk(u.sb) = Some sk и sk.items[i] = SQ⟨pid, ev, off, len, preq⟩, и существует e ∈ M.E, для которой выполнены (a)–(h).
- (a) e.id = ev, e — единственная запись M.E с этим id, и запись не отозвана: ¬RevE(Π, ev, t) (A1-r1).
- (b) Диапазон:
  - 1 ≤ len и off + len ≤ |e.txt|;
  - абсолютный диапазон лежит внутри записи: e.base ≤ q.aoff и q.aoff + len ≤ e.base + |e.txt|;
  - если e.rlen = Some L, то q.aoff + len ≤ L.
- (c) Текст: q.txt = slice(e.txt, off, len), |q.txt| = len и valid(q.txt).
- (d) Привязка:
  - q.ev = ev, q.off = off, q.len = len;
  - q.rev = e.rev, q.obj = e.obj, q.orig = e.orig;
  - q.aoff = e.base + off;
  - q.kid = 𝒫.kid(M), q.ppid = Π.pid;
  - h = ⟨sk.uid, 𝒫.kid(M), Π.pid, c, t⟩.
- (e) Границы графем: BoundaryOK(e, off) ∧ BoundaryOK(e, off + len), относительно исходной ревизии через окно win(e) или подтверждение (A1-4). Кроме того, ни одно окно записи M той же ревизии, содержащее позицию q.aoff или q.aoff + len, не дает оракулу Some false (Лемма 3.8; A1-r1, A1R-08).
- (f) Права и свежесть:
  - выполнены WF_K(M), Fresh(Π, t) и Permitted(Π, ⟨c.subj, e.rev, citation, c.ter, c.pur, t⟩);
  - t < q.vu;
  - для всех t′ ∈ [t, q.vu) выполнены Fresh(Π, t′) и Permitted для того же запроса со временем t′; решение Q на этом интервале не меняется (STAB_a, §13.6).
- (g) Страница:
  - preq = None ⟺ q.page = NoClaim;
  - q.page = Verified⟨fac, gs, as⟩ ⇒ preq = Some⟨fac, _⟩, Covered(M, Π, t, e.rev, fac, q.aoff, len), PgCoh(…), PagesRel(…, gs) и as = Used(…); все Anchor из as — verified, не отозванные к t записи M.A для (e.rev, fac), пересекающие диапазон;
  - q.page = TextOnly⟨fac⟩ ⇒ preq = Some⟨fac, true⟩ и ¬(Covered(…) ∧ PgCoh(…)).
- (h) Функциональность локатора. Возьмем любые два DQ q₁, q₂, полученные при одном M (в одной или разных единицах). Если q₁.rev = q₂.rev, q₁.aoff = q₂.aoff и q₁.len = q₂.len, то q₁.txt = q₂.txt. Если оба получены при одних Π и t и несут Verified для одного fac, их списки страниц совпадают.

Q-основа каждого T — Q-элемент той же единицы (T5(c)), поэтому T1′ покрывает и основу T. Пункт (h) опирается на K4 и PgCoh (L3.2, L3.3) и не выводится из одного среза.

[Следствие T1′(h′), между манифестами; A1-r1, A1R-09] Пусть q₁ получен при M₁, q₂ — при M₂, и K4 выполнено для объединения M₁.E ++ M₂.E. Тогда из q₁.rev = q₂.rev, q₁.aoff = q₂.aoff и q₁.len = q₂.len следует q₁.txt = q₂.txt. Посылку обеспечивает обязательство системы S5 (§16.1). Без S5 межединичное прочтение I9 держится только на FV-A4.

### 13.2. T4 — отказ по умолчанию через независимый предикат

[Теорема T4] Admissible_a(𝒫; Env; u; gate_a(𝒫; Env; u)).

Следствия (каталог отрицательных случаев). Каждое выводится из T4 контрапозицией и механизируется отдельной леммой. Перечень служит тестовым набором и может быть неполным. Полна сама T4.
- **N-U, уровень единицы:**
  - skeleton не декодируется;
  - ¬WF_K (дубликат EvId, недопустимый скаляр или суррогат, несогласованные фрагменты, опровергнутое подтверждение границы, несогласованные окна, Anchor вне ревизий манифеста или за известным концом ревизии);
  - ¬WF_Π;
  - ¬Fresh, включая t < iss и t ≥ iss + Δ;
  - ¬WF_c;
  - дубликат PropId, T со ссылкой не на более ранний Q-элемент, более N_max элементов.

  В каждом из этих случаев Allowed-элементов нет.
- **N-Q, нет DQ при:**
  - отсутствии записи или ее отзыве (RevE; A1-r1);
  - len = 0 или выходе за границу;
  - разрезе графемного кластера;
  - недостаточном контексте без подтверждения;
  - несовпадении sel;
  - Deny, Unknown, отзыве объекта или основания, неактивном правиле;
  - заявлении страницы без покрытия при fb = false.

  Verified невозможен без покрытия и без согласованности страниц (PgCoh). Anchor не из M.A, не verified, отозванный к t или другого fac в as не попадает. Конфликт verified Anchor удерживает только заявление о странице этой цитаты (A1-r1, A1R-10).
- **N-X:** элемент SX получает DW unsupported_type.
- **N-T, нет DT при:**
  - удержанной Q-основе;
  - отсутствии, дублировании или недекодируемости payload;
  - отсутствии или дублировании записи;
  - записи с op ≠ external_model, другим субъектом, территорией, назначением, объектом или диапазоном, с top > t;
  - отсутствии, дублировании или некорректности ревизии политики записи, ее несвежести при top или отсутствии Permitted при top;
  - несовпадении языка;
  - неразбираемом ответе;
  - разрыве, пересечении, выходе за Q, пустом или неупорядоченном сегменте, пустом или недопустимом целевом тексте, границе сегмента не на границе графемы;
  - ¬Permitted(translation).

[Теорема T4c, полнота; факультативна, AV-12] Пусть 𝒫.dec_sk(u.sb) = Some sk и AdmUnit(M,Π,c,t,sk). Тогда U = UnitOk⟨h, items⟩, и для каждого i:
- если sk.items[i] = SQ… и существует q с AdmQ(…, sk.items[i], q), то items[i].d = DQ q;
- для ST и AdmT_a аналогично.

Вместе с Леммой 11.2 T4c точно характеризует gate_a. Для P3 не требуется.

### 13.3. T5 — разделение типов

[Теорема T5] Пусть U = UnitOk⟨h, items⟩. Тогда:
- (a) [Определение] Decision ∈ {DQ, DT, DW}, Unit ∈ {UnitOk, UnitW}. Конструкторов N, F, I и свободного текста нет. DW несет только ω ∈ Reason. Пункт проверяется рецензией определений (спецификационный TCB), а не доказательством.
- (b) is_fact(items[i].d) ⇒ items[i].d = DQ q и для q выполнена T1′.
- (c) Если items[i] = ⟨pid, κ, DT τ⟩, то:
  - κ = KT τ.qref;
  - существует j < i с items[j] = ⟨τ.qref, KQ, DQ q⟩;
  - (τ.rev, τ.aoff, τ.len) = (q.rev, q.aoff, q.len);
  - τ.st = Unreviewed;
  - τ.vu ≤ q.vu.

  T не несет статуса точной цитаты или проверенного факта: у TSt_a нет такого конструктора, is_fact(DT _) ложно.
- (d) Сегменты:
  - Partition(τ.segs, τ.len): исходные сегменты образуют разбиение диапазона своего Q (AV-06);
  - каждая граница сегмента удовлетворяет BoundaryOK относительно записи q;
  - каждый tgt непуст, допустим и не содержит управляющих символов направления.
- (e) Наблюдаемое происхождение (формализовано в A1-r1, A1R-17). Существуют b, tp и r такие, что count(u.pay, pid) = 1, (pid, b) ∈ u.pay, 𝒫.dec_tp(b) = Some tp, count(O, tp.proc) = 1, r ∈ O, r.rid = tp.proc = τ.rid, 𝒫.parseT(r.resp) = Some τ.segs и (τ.prov, τ.mver, τ.gl, τ.tlang) = (r.prov, r.mver, r.gl, r.tlang). Payload лишь выбирает запись r; все поля τ, кроме pid и qref, — функции r и q. Не следует: какую из нескольких законных записей для того же диапазона выберет планировщик — это канал выбора, как и сам skeleton.
- (f) Для ⟨Some h, G⟩ = view(U):
  - (f0) Верность (A1-r1, A1R-01). flat(view(U)) — перестановка списка ⟨blk(items[0]), …, blk(items[|items|−1])⟩. Каждый элемент показан ровно одним блоком, и этот блок — образ его решения:
    - DQ q ↦ QB(q);
    - DT τ ↦ TB(τ) с меткой lab(τ.st);
    - DW ω ↦ WB⟨Some pid, Some κ, ω⟩.

    Скрыть, подменить или продублировать элемент нельзя.
  - (f1) Полнота — следствие (f0). Мультимножество pid всех блоков G равно мультимножеству pid элементов U.
  - (f2) Каждый TB с pid стоит в хвосте группы, голова которой — блок элемента τ.qref, а эта голова — QB. TB никогда не стоит головой группы.
  - (f3) Следствие (f0) и определений QB, TB. Каждый QB имеет label = FoundFragment и iso = Block. Каждый TB имеет iso = Block и в E0a — label = MachineUnreviewed.
  - (f4) Следствие (f0). QB.txt = q.txt соответствующего элемента: в QB нет иного текста.
  - (f5) Головы групп идут в порядке Q- и X-элементов U.
  - (f6) Истечение (A1-r1, A1R-11). Для любого t_d список pid и форма групп view_t(U, t_d) совпадают с view(U). Блок элемента i в view_t равен blk(i), если элемент удержан или t_d < vu, и XB⟨pid, κ⟩ иначе. Поскольку τ.vu ≤ q.vu (c), T-блок не переживает свой Q-блок.

Без (f0) пункты (f1)–(f5) выполнялись бы для view, который отбрасывает блоки или подменяет блок допущенного элемента блоком WB с тем же pid ([A1_ANALYSIS §5](A1_ANALYSIS.md#5-ловушки-пустоты), A1R-01).

### 13.4. T7 — ограниченное невмешательство

[Теорема T7] Для всех 𝒫, M, Π, c, t, H₁, H₂, O₁, O₂, u₁, u₂:
```text
𝒫.dec_sk(u₁.sb) = 𝒫.dec_sk(u₂.sb)  →
  hiQ(gate_a(𝒫; ⟨M,Π,H₁,O₁,c,t⟩; u₁)) = hiQ(gate_a(𝒫; ⟨M,Π,H₂,O₂,c,t⟩; u₂))
```
Произвольный T payload, произвольные записи PEP с произвольными ответами модели и произвольная история политик не меняют решений и полей Q:
- среза;
- локаторов;
- статуса страницы;
- срока;
- причин удержания;
- позиций T.

Требование валидности K, Π, c, t не нужно. Это сильнее формулировки FORMAL_MODEL §5: при невалидном входе обе стороны дают одинаковый UnitW.

Квантор по O и H обязателен: ответы модели в O — недоверенные данные (I7). Они зависят от текста книги, который сам недоверен, от провайдера и модели, а в будущих режимах со свободным текстом — и от генератора. По PEP-2 в E0 у генератора нет свободного текста в запросе, но квантор нужен в любом случае (A1-r1, A1R-15). T7 с фиксированным O пропускает мутанта, который удерживает Q по содержимому ответа ([A1_ANALYSIS](A1_ANALYSIS.md#44-t7), A1-F05).

[Следствие T7-view] Списки голов групп view(U₁) и view(U₂) совпадают: те же QB и те же WB Q-элементов в том же порядке.

[Лемма 13.4.1, локальность Q] Если U = UnitOk и sk.items[i] = SQ…, то items[i].d = admitQ(M, Π, c, t, sk.items[i]). Решение Q не зависит от других элементов единицы.

### 13.5. Non-vacuity и вспомогательные леммы

Гипотезы non-vacuity переименованы в A1-r1: H-GB, H-DEC, H-SIG → NV-GB, NV-DEC, NV-SIG (A1R-25). NV-DEC и NV-SIG ослаблены так, чтобы им удовлетворяли реальные параметры (A1R-05). Добавлены NV-FR и условие схемы N_max ≥ 2.

[Гипотеза NV-GB] Правила GB1/GB2 UAX #29 на краях окна:
- ∀ W, be. W ≠ ⟨⟩ → 𝒫.gbw(W, true, be, 0) = Some true;
- ∀ W, bs. W ≠ ⟨⟩ → 𝒫.gbw(W, bs, true, |W|) = Some true.

[Гипотеза NV-FR] Край фрагмента без контекста не решается окном: 𝒫.gbw(⟨U+0628⟩, false, true, 0) = None. Для корректного оракула UAX #29 это верно: граница перед буквой зависит от предыдущего скаляра (например, после Prepend по GB9b ее нет).

[Набор свидетелей 𝒲] Конкретные ограниченные значения:
```text
sk₁ := ⟨uid 1, ⟨SQ⟨1, 1, 0, 1, None⟩, ST⟨2, 1⟩⟩⟩               -- (i)
sk₂ := ⟨uid 1, ⟨SQ⟨1, 1, 0, 1, Some⟨40, false⟩⟩, ST⟨2, 1⟩⟩⟩    -- (ii)
sk₃ := ⟨uid 1, ⟨SQ⟨1, 3, 0, 1, None⟩⟩⟩                         -- (iii)
sk₄ := ⟨uid 1, ⟨SQ⟨1, 4, 0, 2, Some⟨40, false⟩⟩⟩⟩               -- (iv)
tp₀ := ⟨proc 9, tlang 2⟩ ;   gs₀ := ⟨⟨0, 1, ⟨U+0062⟩⟩⟩
```

[Гипотеза NV-DEC] Декодеры достигают значений свидетелей:
- ∀ x ∈ {sk₁, sk₂, sk₃, sk₄}. ∃ b. 𝒫.dec_sk(b) = Some x;
- ∃ b. 𝒫.dec_tp(b) = Some tp₀;
- ∃ b. 𝒫.parseT(b) = Some gs₀.

Значения 𝒲 ограничены (bounded), поэтому для реального кодека NV-DEC следует из C1 (§15). Сюръективность на все значения, как в A1-r0, ложна для кодека u64 (A1R-05).

[Гипотеза NV-SIG, E0b] Существует ключ, для которого подпись возможна: ∃ k. ∀ b. ∃ s. 𝒫.sig_ok(k, b, s) = true. Это корректность схемы подписи для действительного ключа. Форма A1-r0 «∀ k» ложна для идентификатора без ключа.

[Теорема NV_a] Для всех 𝒫, удовлетворяющих NV-GB и NV-DEC, при N_max ≥ 2 выполнено:
- (i) существуют Env и u, для которых gate_a = UnitOk⟨h, ⟨⟨1, KQ, DQ q⟩, ⟨2, KT 1, DT τ⟩⟩⟩ и τ.st = Unreviewed;
- (ii) существуют Env и u, для которых gate_a содержит DQ q с q.page = Verified⟨_, ⟨g⟩, _⟩;
- (iii) при дополнительной NV-FR существуют Env и u, для которых gate_a содержит DQ q из фрагмента: q.aoff ≠ q.off. При этом граница в начале установлена подтверждением: для записи e цитаты 𝒫.gbw(win(e), sot(e), eot(e), |e.cl| + q.off) = None и e.base + q.off ∈ e.att (A1-r1, A1R-06);
- (iv) существуют Env и u, для которых gate_a содержит DQ q с q.page = Verified⟨_, ⟨g₁, g₂⟩, _⟩ и g₁ ≠ g₂: цитата через границу страниц (P-02; A1-r1, A1R-06).

[Теорема NV_sat, совместная выполнимость гипотез; A1-r1, A1R-06] ∃ 𝒫. NV-GB(𝒫) ∧ NV-FR(𝒫) ∧ NV-DEC(𝒫) ∧ NV-SIG(𝒫). Свидетель 𝒫₀:
```text
gbw₀(W, bs, be, j) := Some true, если W ≠ ⟨⟩ ∧ ((bs ∧ j = 0) ∨ (be ∧ j = |W|));  иначе None
dec_sk₀(⟨k⟩) := Some sk_k при k ∈ {1,2,3,4};   dec_sk₀(b) := None иначе
dec_tp₀(⟨0⟩) := Some tp₀;  parseT₀(⟨0⟩) := Some gs₀;  иначе None
kid₀(M) := 0 ;   sig_ok₀(k, b, s) := (k = 0)
```
NV_sat вместе с NV_a и NV_b дает конкретный вход с непустым выпуском. Импликации «∀ 𝒫. NV-… → ∃ …» тем самым не пусты. Механизация — задача W7 плана.

Явные свидетели Env — в [A1_ANALYSIS §4.5](A1_ANALYSIS.md#45-non-vacuity-свидетели). Теорема исключает «доказательства» о пустом выпуске (A1-5) и о пустой ветви фрагмента. Гипотезы входят посылками, а не аксиомами.

[Леммы рефлексии и свойства — обязательная часть механизации]
- L2.2 (срез), L3.1–L3.3, L3.4 (якорь окна), L5.1–L5.4;
- L3.5: wf_K = true ⟺ WF_K;
- L5.6: fresh(Π,t) = true ⟺ Fresh(Π,t);  L6.1: wf_c(c) = true ⟺ WF_c(c)  (A1R-17);
- L4.1: bstat(e,i) = Yes ⟺ BoundaryOK(e,i);
- L7.1: wf_unit = true ⟺ WF_unit;
- L10.1: part(gs,n) = true ⟺ Partition(gs,n) — цепочка равносильна точному упорядоченному покрытию;
- L10.2: cover(M,Π,t,…) = Some⟨gs, as⟩ ⟺ Covered ∧ PgCoh ∧ PagesRel(…, gs) ∧ as = Used, и cover = None ⟺ ¬(Covered ∧ PgCoh). В A1-r0 направление ⇐ требовало K6 (A1R-17); в A1-r1 PgCoh входит в условие;
- L5.7: leaseQOK ⟺ leaseQ (как L5.3);
- L10.3: при K1: lookup(M,ev) = Some e ⟺ e ∈ M.E ∧ e.id = ev ∧ ∀ e′ ∈ M.E. e′.id = ev → e′ = e  (A1R-17);
- L10.4: фильтры TS2 и TS4 дают одноэлементный список ⟨x⟩ ⟺ count = 1 и x — этот элемент  (A1R-17);
- L8.1: булевы проверки TS5 ⟺ RecBind, RecPol;
- Лемма 11.2, Лемма 13.4.1.

### 13.6. Устойчивость решения на сроке

[Теорема STAB_a; A1-r1, по A1R-13 и A1R-10] Пусть gate_a(𝒫; ⟨M,Π,H,O,c,t⟩; u) = UnitOk⟨h, items⟩ и items[i].d — DQ q или DT τ со сроком vu. Тогда для всех t′ ∈ [t, vu) выполнено gate_a(𝒫; ⟨M,Π,H,O,c,t′⟩; u) = UnitOk⟨h′, items′⟩, где h′ отличается от h только временем, и items′[i] = items[i].

Срок vu — это интервал, на котором то же вычисление дает то же решение элемента при той же ревизии Π. Отзыв, опубликованный в новой ревизии Π′, вступает в силу не позже свежести Π (FV-A8).

Схема.
- Уровень единицы: Fresh(Π, t′), так как t′ < vu ≤ Π.iss + Π.Δ; остальные проверки G от времени не зависят.
- Q: eval стабилен на [t, lease) по L5.2; RevE для e.id и RevA для Anchor из as_Q не меняются до leaseQ по построению ChgK. Anchor, не пересекающие диапазон, на cover не влияют. Значит, cover, leaseQ и DQ совпадают.
- T: основа q совпадает, так как τ.vu ≤ q.vu. RecBind выполнено, потому что top ≤ t ≤ t′; RecPol от t не зависит; Permitted(translation) стабилен до lease(Π, rqT) ≥ τ.vu.

Для удержанных элементов теорема не утверждается: правило, вступающее в силу позже, может разрешить элемент.

## 14. E0b: рецензированный перевод

E0b добавляет рецензированный T. Изменяются только шаг статуса T и входы. Проверки уровня единицы не меняются.

### 14.1. Данные

[Опр. 14.1] В A1-r1 отчет обозначается rp, а не ρ: ρ — правило политики (A1R-25).
```text
AuthEntry ae := ⟨ reviewer, key : KeyId, proto : ProtoId, tl : Pat, from, until : Time
                , revoked : Option Time ⟩                         -- в Π.auth
                -- ключ полномочия — тройка (reviewer, proto, key) (A1-r1, A1R-12)
CC := ⟨ schema, kind := T, rev, aoff, len, src : Text, tlang, segs, prov, mver, gl
      , ctx := None, frames := None, deps := None, A := None, D := None ⟩
canonT(q, r, gs) := ⟨schema, T, q.rev, q.aoff, q.len, q.txt, r.tlang, gs, r.prov, r.mver, r.gl,
                     None, None, None, None, None⟩
Report rp := ⟨ repid, cc : CC, reviewer, proto, key : KeyId, verdict ∈ {Accept, Reject, Contested}
             , iss, exp : Time, sig ⟩ ;   body(rp) := rp без sig      -- key в body (A1R-12)
Rv : list Report                       -- доверенный вход: все отчеты хранилища для digest(CC) каждого T единицы
𝒫_b := 𝒫 + sig_ok : KeyId → Body → Sig → 𝔹
```
Поля CC, которые в E0b отсутствуют, кодируются явным None (FORMAL_MODEL §4). Отчеты получает сам gate из доверенного хранилища по дайджесту CC, который вычисляет сам (§16.2). Хранилище только для добавления (S8, §16.6). Планировщик отчетов не предъявляет. Поэтому скрыть отрицательную рецензию, просто не передав ее, нельзя (A1-F09). Полнота выдачи хранилища — внешняя предпосылка FV-A16. Идентификатор отчета — дайджест его тела (repid := digest(obj(report, body(rp))), §15). Поэтому два отчета с одним repid совпадают (FV-A2), а V строится с удалением повторов (A1R-21).

### 14.2. Правило статуса

[Опр. 14.2]
```text
auth(Π,rp)     := ⟨ ae ∈ Π.auth | (ae.reviewer, ae.proto, ae.key) = (rp.reviewer, rp.proto, rp.key) ⟩
AuthOK(Π,rp,t) :⇔ auth(Π,rp) = ⟨ae⟩ ∧ m(ae.tl, rp.cc.tlang) ∧ ae.from ≤ rp.iss < ae.until
                 ∧ (ae.revoked = None ∨ t < ae.revoked) ∧ 𝒫.sig_ok(rp.key, body(rp), rp.sig)
AuthAmb(Π,rp)  :⇔ |auth(Π,rp)| ≥ 2 ∧ 𝒫.sig_ok(rp.key, body(rp), rp.sig)
ValidAcc(Π,rp,cc,t) :⇔ rp.cc = cc ∧ rp.verdict = Accept ∧ AuthOK(Π,rp,t) ∧ rp.iss ≤ t < rp.exp
ValidNeg(Π,rp,cc,t) :⇔ rp.cc = cc ∧ rp.verdict ∈ {Reject, Contested} ∧ AuthOK(Π,rp,t) ∧ rp.iss ≤ t
AmbNeg(Π,rp,cc,t)   :⇔ rp.cc = cc ∧ rp.verdict ∈ {Reject, Contested} ∧ AuthAmb(Π,rp) ∧ rp.iss ≤ t
st_b(Π,Rv,cc,t) := Withheld review_negative,             если ∃ rp ∈ Rv. ValidNeg(Π,rp,cc,t)
                 | Withheld review_ambiguous_authority,  иначе если ∃ rp ∈ Rv. AmbNeg(Π,rp,cc,t)
                 | Reviewed V,  иначе если V := sort_uniq⟨(rp.proto, rp.repid) | rp ∈ Rv, ValidAcc(Π,rp,cc,t)⟩ ≠ ⟨⟩
                 | Unreviewed,  иначе
```
Асимметрия сделана намеренно и безопасна:
- Положительный отчет требует действующего срока. Отрицательный блокирует и после своего срока, но только пока полномочие рецензента не отозвано. Так машинный перевод, ранее признанный неверным, не возвращается как непроверенный, когда истек срок отрицательного отчета.
- Неоднозначное полномочие (две и более записи с той же тройкой) для принимающего отчета делает отчет недействительным, а для отрицательного удерживает T с причиной review_ambiguous_authority. Это fail-closed для отрицательных отчетов (A1-r1, A1R-12).
- Отчет рецензента, которого нет в реестре (auth пуст), не учитывается ни в каком направлении. Иначе любой, кто способен записать отчет в хранилище, мог бы удерживать переводы. Поэтому предложение рецензента «count ≠ 1 удерживает» принято только для count ≥ 2.

Ротация ключа рецензента — новая запись с новым ключом. У прежней записи по S7 может уменьшиться только until, и не раньше момента изменения. Удаление записей запрещено. Поэтому отрицательные отчеты, подписанные прежним ключом в его окне, продолжают учитываться: контрпример A1R-12 устранен. Отзыв полномочия по причине (revoked) прекращает учет всех отчетов этой записи — это намеренно.

Недействительный отчет (подпись, полномочие, срок, другой CC) не учитывается. Статуса reviewed он не дает, а T остается unreviewed или удерживается по общим правилам. Это реализует FORMAL_MODEL §3.3: предъявленная, но невалидная или истекшая рецензия не дает reviewed.

### 14.3. Повторное использование рецензий

**[Решение §8.7; AV-09; замечание руководящего архитектора о синхронизации binding с манифестом выпуска]** Рецензия связывается с содержанием, а не с идентичностями снимков. CC включает:
- точные исходные скаляры и абсолютный локатор (rev, aoff, len, src);
- содержание T (tlang, segs);
- наблюдаемого производителя (prov, mver);
- дайджест глоссария.

CC не включает kid манифеста единицы, Π.pid, контекст запроса и rid записи PEP.

Отчет применим ровно тогда, когда gate заново вычисляет равный CC. Любое изменение связанного поля дает другой CC, и отчеты к нему не относятся: молчаливого переиспользования нет. Права проверяются при каждом выпуске по текущей Π (TS8), полномочия рецензента — по текущему Π.auth в момент t.

Консервативный вариант «новая рецензия при любом изменении K/A/D/Π» отвергнут:
- K — манифест конкретной единицы, поэтому такая привязка сделала бы каждую рецензию одноразовой;
- Π меняется при любом отзыве где угодно, и это обнулило бы все рецензии (H9).

Поля A, D, frames, deps и ctx в E0b равны None. При введении E1/E2 они заполняются в новой версии схемы, и прежние отчеты к новым CC не применяются.

### 14.4. Функция gate_b

[Опр. 14.3] Env_b := ⟨M, Π, H, O, Rv, c, t⟩. gate_b совпадает с gate_a, кроме шага TS9, который заменяется на TS9b:
```text
TS9b  cc := canonT(q, r, gs);  st := st_b(Π,Rv,cc,t)
      st = Withheld ω ⇒ DW ω
      иначе DT ⟨pid, qref, q.rev, q.aoff, q.len, r.tlang, gs, st, r.rid, r.prov, r.mver, r.gl, v⟩,
      v := min( {lease(Π,rqT), q.vu} ∪ Fut(Rv,cc,t) ∪ Exp(Π,Rv,cc,t,st) )
Fut(Rv,cc,t)          := { rp.iss | rp ∈ Rv, rp.cc = cc, rp.iss > t }        -- A1-r1, A1R-13
Exp(Π,Rv,cc,t,Unreviewed) := ∅
Exp(Π,Rv,cc,t,Reviewed V) := { rp.exp | rp ∈ Rv, ValidAcc(Π,rp,cc,t), (rp.proto, rp.repid) ∈ V }
                           ∪ { θ | такие rp, ae ∈ auth(Π,rp), ae.revoked = Some θ, θ > t }
```
В A1-r0 срок не учитывал отчеты, которые вступают в силу после t. До vu показывался статус, который gate_b в тот же момент уже не выдал бы (A1R-13). Fut закрывает это для всех вердиктов и для unreviewed T.

### 14.5. Предикат допустимости E0b

[Опр. 14.4] AdmT_b := (AT1)–(AT7) из AdmT_a ∧ (AT8b) ∧ StatusOK, где cc := canonT(q, r, τ.segs):
```text
(AT8b) τ совпадает с AT8, кроме st и vu;  τ.vu = min( {vT, q.vu} ∪ Fut(Rv,cc,t) ∪ Exp(Π,Rv,cc,t,τ.st) )
       (Fut и Exp — множества по определению выше; ValidAcc — декларативный предикат)
StatusOK :⇔ ¬∃ rp ∈ Rv. ValidNeg(Π,rp,cc,t) ∧ ¬∃ rp ∈ Rv. AmbNeg(Π,rp,cc,t)
          ∧ ( τ.st = Unreviewed → ¬∃ rp ∈ Rv. ValidAcc(Π,rp,cc,t) )
          ∧ ( τ.st = Reviewed V → V ≠ ⟨⟩ ∧ NoDup(V)
                ∧ (∀ (pr,id) ∈ V. ∃ rp ∈ Rv. rp.repid = id ∧ rp.proto = pr ∧ ValidAcc(Π,rp,cc,t))
                ∧ (∀ rp ∈ Rv. ValidAcc(Π,rp,cc,t) → (rp.proto, rp.repid) ∈ V) )
```
Admissible_b получается из Admissible_a заменой AdmT_a на AdmT_b.

### 14.6. Теоремы E0b

[Опр. 14.5, вложение ι; A1-r1, A1R-18] Reason_a ⊂ Reason_b, причем Reason_b ∖ Reason_a = {review_negative, review_ambiguous_authority}. ι — тождество на Reason и QuoteOut, ι(Unreviewed_a) := Unreviewed_b; на TransOut, Decision, Item и Unit ι продолжается поэлементно.

- **[T1′_b]** Формулировка T1′ для gate_b.
- **[T4_b]** Admissible_b(𝒫_b; Env_b; u; gate_b(…)). Следствия:
  - reviewed невозможен без действительного принимающего отчета на тот же CC;
  - отчет на другой источник, диапазон, скаляры, язык, сегменты, модель, глоссарий, вид или схему не дает reviewed;
  - истекший, неуполномоченный, отозванный, неверно подписанный или с неоднозначным полномочием принимающий отчет не дает reviewed;
  - любой действительный отрицательный отчет и любой отрицательный отчет с неоднозначным полномочием исключают DT, и такой T не показывается как unreviewed;
  - ротация ключа рецензента не снимает учет прежних отрицательных отчетов (при S7).
- **[T5_b]** T5 с заменами:
  - в (c): τ.st ∈ TSt_b;
  - в (f3): label TB = lab(τ.st), то есть ReviewedBy(протоколы V) тогда и только тогда, когда τ.st = Reviewed V, и MachineUnreviewed тогда и только тогда, когда τ.st = Unreviewed.
- **[T7_b]** T7 для gate_b с дополнительным квантором по Rv₁, Rv₂.
- **[STAB_b; A1-r1, A1R-13]** STAB_a для gate_b: если DT τ выпущен при t, то для всех t′ ∈ [t, τ.vu) gate_b при t′ (с теми же Env_b, кроме t) выпускает тот же элемент, включая st и vu. Схема:
  - отрицательные отчеты с iss ≤ t, недействительные при t, недействительны и при t′: AuthOK со временем может только перестать выполняться;
  - отчеты с iss ∈ (t, t′] исключены, так как t′ < min Fut;
  - принимающие отчеты из V действуют до min Exp > t′;
  - остальное — как в STAB_a.
- **[NV_b]** При NV-GB, NV-DEC, NV-SIG и N_max ≥ 2 существует вход с DT τ, τ.st = Reviewed _. Ключ рецензента в свидетеле — ключ k из NV-SIG, он же поле key отчета.
- **[CONS, консервативность; D10]** Для всех Env и u:
  - (1) gate_b(Env, Rv := ⟨⟩) = ι(gate_a(Env));
  - (2) для любого Rv: hiQ(gate_b(Env, Rv)) = hiQ(ι(gate_a(Env)));
  - (3) каждый DT τ из gate_b с τ.st = Unreviewed удовлетворяет AT1–AT7 из AdmT_a и AT8, где равенство τ.vu = min(vT, q.vu) заменено неравенством τ.vu ≤ min(vT, q.vu). Равенство выполнено, если в Rv нет отчетов на его CC с iss > t. В A1-r0 пункт (3) требовал равенства и в A1-r1 с границей Fut был бы ложен; уточнено автором;
  - (4) (A1-r1, A1R-18) для любого Rv:
    - gate_b = UnitW ω ⟺ gate_a = UnitW ω;
    - если элемент i в gate_b — DT τ_b, то в gate_a он DT τ_a, где τ_b совпадает с ι(τ_a) вне st и vu и τ_b.vu ≤ τ_a.vu;
    - если элемент i в gate_b — DW ω, то в gate_a он DW ω, либо ω ∈ {review_negative, review_ambiguous_authority} и в gate_a он DT.

  E0b не выпускает T, который E0a удерживает, и меняет у допущенного T только статус и срок (в сторону уменьшения). Формулировки, доказанные для E0a, при переходе к E0b не ослабляются.
- **[BIND, полнота связывания; FORMAL_MODEL §4]** canonT(q₁, r₁, g₁) = canonT(q₂, r₂, g₂) → (q₁.rev, q₁.aoff, q₁.len, q₁.txt) = (q₂.rev, q₂.aoff, q₂.len, q₂.txt) ∧ (r₁.tlang, r₁.prov, r₁.mver, r₁.gl) = (r₂.tlang, r₂.prov, r₂.mver, r₂.gl) ∧ g₁ = g₂.

  Лемма тривиальна в символической модели. Ее ценность в проверке спецификации: мутант canonT, опускающий любое поле, ее нарушает. Мутант, добавляющий лишнее поле (например, kid), BIND не ловит; он ломает переиспользование, а не безопасность (§14.3). Остальные подменяемые поля:
  - роль, ключ и полномочия проверяются через AuthOK;
  - вид и схема входят в CC;
  - формула, рамки, контекст и зависимости равны None;
  - срок отчета проверяется через iss/exp.

## 15. Каноническое кодирование, дайджесты, подписи

**[Решение §8.4; AV-15; F3-02]** В модели связывание — структурное равенство. Параметр 𝒫.kid и дайджесты символические. Реальная система использует кодирование ниже. Его корректность — отдельная проверяемая спецификация системного TCB.

[Опр. 15.1, кодирование enc на универсуме значений первого порядка]

| Значение | Кодирование |
|---|---|
| натуральное n (bounded) | 8 байт big-endian |
| Text | u64 длины в байтах ‖ UTF-8 (RFC 3629: без суррогатов и избыточных форм) |
| Bytes | u64 длины ‖ байты |
| список | u64 числа элементов ‖ enc элементов по порядку |
| None / Some v | 0x00 / 0x01 ‖ enc(v) |
| сумма Cₖ v | байт номера конструктора по схеме ‖ enc(v); неизвестный номер отклоняется. Исключение — элемент skeleton: он обрамлен как ⟨tag, pid, body⟩, и неизвестный tag декодируется в SX⟨pid, tag, body⟩ без отклонения единицы (A1-r1, A1R-14) |
| запись | enc полей в фиксированном порядке схемы, без имен |
| множество (M.E, M.A, as, V) | список, строго возрастающий по лексикографическому порядку enc элементов; повторы и неупорядоченность отклоняются |

Объект верхнего уровня: obj(Tag, v) := enc_bytes(DS_Tag) ‖ enc_u64(schema) ‖ enc(v), digest(Tag, v) := H(obj(Tag, v)). Метки доменного разделения DS_Tag — различные ASCII-строки:
- `idris:e0:entry`, `idris:e0:anchor`, `idris:e0:manifest`;
- `idris:e0:policy`, `idris:e0:skeleton`, `idris:e0:tpayload`;
- `idris:e0:pep-record`;
- `idris:e0:quote`, `idris:e0:translation`, `idris:e0:unit`, `idris:e0:signed-unit`;
- для E0b: `idris:e0b:claim-t`, `idris:e0b:report`.

[Свойства кодека, системный TCB; механизируемы отдельной задачей W11 плана, не входят в ядро E0]
- **C1, обращение:** dec(enc v) = Some v.
- **C2, каноничность:** dec(b) = Some v → enc(v) = b. Отсюда дайджест декодированного значения равен дайджесту входных байт.
- **C3, беспрефиксность:** enc(v) не является собственным префиксом enc(w) для значений одного типа, и конкатенация инъективна.
- **C4, доменное разделение:** obj(T, v) = obj(T′, v′) → T = T′ ∧ v = v′.

Схема доказательства — индукция по структуре типа: префиксы длины делают каждое поле самоограниченным. C2 обязывает декодеры отклонять неканонические формы (R6 в §16.5).

[Предложение для threat model; не принято этим документом] Алгоритмы H и Sig — параметры системы. Кандидаты:
- H = SHA-256 (FIPS 180-4);
- Sig = Ed25519 (RFC 8032) с единым для сервера и клиента правилом проверки, так как известны расхождения реализаций в краевых случаях проверки.

Ключи:
- ключ подписи выпуска K_rel находится только в границе gate+signer;
- key_id входит в подписываемый объект;
- ротация — перекрывающимися окнами действия;
- компрометация — отзыв key_id в доверенном списке клиента с пределом свежести;
- ключи рецензентов — в Π.auth (E0b);
- записи PEP подписываются ключом K_pep или пишутся в доверенное хранилище только PEP.

Окончательный выбор делается в threat model P0-design после проверки лицензий, безопасности и платформ (AGENTS). Стойкость H и Sig — внешние предпосылки FV-A2 и FV-A3.

## 16. Обязательства системы вне чистой функции

Эти свойства не доказываются в модели E0. Они проверяются threat model, тестами, red team и в будущем — моделью трасс T3.

**16.1. Сборка манифеста [Система; §8.1].**
```text
assemble(S, sk) := ⟨ schema
                   , sort_uniq⟨S[ev] | SQ⟨_,ev,…⟩ ∈ sk.items, ev ∈ dom S⟩
                   , sort_uniq⟨a ∈ S | a.st = verified, существует SQ⟨_,ev,off,len,Some⟨fac,_⟩⟩ ∈ sk.items
                            с S[ev].rev = a.rev, a.fac = fac,
                            [a.off, a.off+a.len) ∩ [S[ev].base+off, S[ev].base+off+len) ≠ ∅⟩ ⟩
```
- (S1) M зависит только от S и sk.
- (S2) S только для добавления. Записи неизменяемы, а адрес записи равен H(obj(Tag, record)) (FV-A1, FV-A2).
- (S3) M хранится с подписанной единицей под kid(M).
- (S4) TextRevision идентифицируется дайджестом полного содержимого, когда оно известно. Если ревизия задана провайдером, защита от подмены текста под тем же идентификатором — K4 в пределах манифеста (A1-F01) и S5 между манифестами.
- (S5, A1-r1, A1R-09) Хранилище S согласовано по K4: запись нового фрагмента отклоняется, если она несогласована по K4 с уже хранящимися записями той же ревизии (другие скаляры в общей позиции, другой obj или rlen). Тогда K4 выполнено для объединения записей любых манифестов из S, и функциональность локатора верна между единицами (Следствие T1′(h′)). Если провайдер изменил текст под прежним идентификатором, acquisition присваивает новую TextRevision по содержимому.
- (S6, A1-r1, A1R-07) Повторные ссылки skeleton на одну запись или пересечение одного Anchor несколькими цитатами не создают дубликатов в M (sort_uniq). Иначе две цитаты из одной Entry нарушали бы K1, и удерживалась бы вся единица.

**16.2. Verify-then-sign [Система; A1-2; AV-02].** Подпись в момент t_s := Clock():
- sk := dec_sk(u.sb);
- M := assemble(S, sk);
- Π := PolicyStore.current(t_s);
- O := PEPStore[rid из payload];
- H := PolicyStore[ppid из O];
- Rv := ReportStore[digest(CC)] (E0b);
- U := gate(𝒫; M, Π, H, O, (Rv,) c, t_s; u);
- σ := Sig(K_rel, obj(`idris:e0:signed-unit`, ⟨U, kid(M), digests(O, H, Rv), key_id⟩)).

Signer подписывает только собственное повторное вычисление. Объект, переданный извне, никогда не подписывается. Ранее вычисленный результат gate — лишь кэш, сравнение с ним не заменяет вычисления. Свежесть Π и отзыв проверяются заново при подписи, так как используется текущая ревизия Π при t_s.

**SIGN-SOUND** ([Система], условно при FV-A1, FV-A3, FV-A13, FV-A15): всякая действительная подпись ключом K_rel удостоверяет U = gate(…) на входах доверенных хранилищ в момент t_s при текущей Π.

**16.3. Срок при выдаче и показе [Система; A1-2].** Срок поэлементный, срока уровня единицы нет:
- API выдает элемент только при t_r < vu;
- клиент показывает элемент только при действительной подписи и t_d < vu по своим часам (FV-A8);
- иначе требуется новое вычисление.

Общий срок min по всем элементам связал бы показ Q со сроком T и нарушил бы смысл T7 (A1-F06).

**16.4. Контракт PEP [Система; A1-1; AV-01].** Модель событий трассы:
```text
ev ::= Decide⟨did, q : Req, ppid, outcome⟩@t | Exec⟨op, q, rid⟩@t | Rec⟨r⟩@t | Release⟨σ⟩@t
Prot := {external_model, ocr, acquisition, storage, index, discovery, remote_view, export, log, debug, cache, offline}
PEP-1 (посредничество) ∀ Exec⟨op,q,rid⟩@t₁ с op ∈ Prot. ∃ Decide⟨did,q,ppid,Allow⟩@t₀, t₀ ≤ t₁,
       Fresh(H[ppid], t₀) ∧ Permitted(H[ppid], q) ∧ t₁ < lease(H[ppid], q);  и Rec⟨r⟩ с r.rid = rid
       и полями из q пишется до любого Release, ссылающегося на rid
PEP-2 (минимальность и закрытый состав запроса; A1-r1, A1R-15) запрос external_model в E0 строит PEP
       только из полей закрытого перечня:
         идентификатор шаблона запроса (закреплен версией схемы),
         скаляры диапазона (q.obj, aoff, len), полученные PEP самим из доверенного хранилища,
         целевой язык tlang,
         глоссарий по дайджесту gl из доверенного хранилища.
       Свободного текста генератора в запросе нет. Генератор не передает провайдеру ни текст
       корпуса, ни пользовательский ввод, ни аннотации. Свободный текст генератора возможен только
       будущей отдельной защищенной операцией со своим правилом политики и проверкой содержимого
       (по ADR)
PEP-3 (побочные каналы; A1-r1, A1R-15) любая содержательная запись в журнал, отладочный вывод, кэш
       или экспорт есть Exec операции log/debug/cache/export над своим объектом и требует решения
       политики. Содержательная — содержащая хотя бы одно из:
         скаляры из S, ответы моделей, пользовательский ввод (запросы, выделения),
         аннотации и хаваши, тексты T.
       Без решения пишется только телеметрия из закрытого перечня полей без содержания
       (идентификаторы, коды причин, длительности, размеры). Объекты PEP-3 шире Req.obj модели E0
       (RevId): классы объектов пользовательских данных задаются в threat model; модель E0 их не читает
PEP-4 (отсутствие обхода) у процесса генератора нет иного сетевого или файлового канала к провайдерам,
       хранилищам и журналам, кроме PEP (FV-A14; свойство развертывания)
```

**16.5. Обязательства refinement, вытекающие из A1.** Это требования к реализации на Rust для приемки E0a. Они проверяются тестами или доказательством соответствия.
- R1. Ограничения ресурсов уровня единицы зависят только от байт skeleton и числа элементов. Лимиты payload, записи и ответа поэлементные и дают DW.
- R2. Ошибка, паника или таймаут при обработке T не прерывает всю единицу. Обработка T изолирована поэлементно.
- R3. Идентичность Q-утверждения — (uid, pid) из skeleton. Она никогда не вычисляется из дайджеста payload, O или единицы.
- R4. assemble использует только ссылки skeleton (S1).
- R5. Арифметика u64 с проверкой: переполнение off + len приводит к bad_span. Так как |txt| < 2^64, это совпадает с семантикой модели. Суммы base + off ≤ hi(e) и iss + Δ ограничены условиями K3 и WF_Π, поэтому в модели некодируемых значений нет (A1-r1, A1R-16: в A1-r0 модель могла выдать aoff = 2^64 при допустимых полях).
- R6. Декодеры отклоняют неканонические кодировки (C2), поэтому равенство skeleton по значению равносильно равенству байт. SX хранит body, поэтому enc(SX⟨pid, tag, body⟩) восстанавливает исходные байты, и C2 выполняется и для неизвестных видов (A1-r1, A1R-14: в A1-r0 SX⟨pid, tag⟩ отбрасывал тело, и разные байты декодировались в одно значение).
- R7. Результат не зависит от порядка вычисления элементов: функция чистая.

**16.6. Обязательства хранилищ E0b [Система; A1-r1, A1R-12, A1R-13, A1R-21].**
- (S7) Реестр полномочий Π.auth в последовательных ревизиях Π только дополняется. Записи не удаляются. У записи может уменьшиться until (не раньше момента изменения) и revoked может перейти из None в Some θ (θ не раньше момента изменения). Ротация ключа — новая запись.
- (S8) Хранилище отчетов только для добавления, repid — дайджест тела отчета. Отчет с iss позже момента записи (с допуском расхождения часов из FV-A15) отклоняется при записи. Поэтому в нормальной работе Fut пусто, а граница vu по Fut — защита на случай нарушения S8.

## 17. Предпосылки и границы доверия

### 17.1. Параметры модели и гипотезы

| Параметр 𝒫 | Роль | Гипотезы в теоремах безопасности | Гипотеза NV | Требование к реальной системе |
|---|---|---|---|---|
| gbw | оракул границ графем по окну | нет | NV-GB (GB1/GB2), NV-FR | FV-A5, FV-A17 |
| dec_sk, dec_tp | декодеры skeleton и payload | нет | NV-DEC (значения 𝒲) | C1–C4, R6 |
| parseT | разбор ответа провайдера | нет | NV-DEC (gs₀) | верный разбор закрепленного формата: от него зависит смысл T5(e), не безопасность |
| kid | идентичность манифеста | нет | — | kid(M) = H(obj(manifest, M)), FV-A2 |
| sig_ok (E0b) | проверка подписи рецензента | нет | NV-SIG (∃ k) | FV-A3, FV-A11 |

Ожидаемый вывод `Print Assumptions` для T1′, T4, T5, T7, NV, CONS и BIND — «Closed under the global context». Параметры и гипотезы входят посылками.

### 17.2. Внешние предпосылки и смысл теорем для системы

FV-A1…FV-A13 сохраняются из [FORMAL_VERIFICATION §3](../foundations/FORMAL_VERIFICATION.md#3-явные-предпосылки) и FORMAL_MODEL §7. A1 добавляет FV-A14…FV-A17. Каждая из них нужна для одного из прочтений ниже; ни одна не используется в доказательствах модели.

| ID | Предпосылка | Нужна для прочтения |
|---|---|---|
| FV-A1 | Неизменяемость и целостность S и M | q.txt — скаляры записи, которая была в хранилище |
| FV-A2 | Стойкость H к коллизиям | структурное равенство модели ⇔ равенство дайджестов; kid, CC, единица |
| FV-A3 | Неподделываемость Sig, изоляция K_rel и ключей рецензентов | SIGN-SOUND; подлинность отчетов E0b |
| FV-A4 | Корректность импорта и acquisition: e.txt, cl, cr, att, base, rlen соответствуют R | q.txt = R[aoff, aoff+len); границы относительно R |
| FV-A5 | Закрепленная версия Unicode | воспроизводимость BoundaryOK |
| FV-A6 | Верность метаданных и проверенных Anchor изображению (β, γ) | смысл «страница» сверх согласованности с M |
| FV-A7 | Корректность реестра прав; достоверность заявленных ter/pur | ε сверх согласованности с Π |
| FV-A8 | Предел свежести Δ, часы клиента | показ только при t_d < vu |
| FV-A9 | Ядро Rocq, компилятор, ОС | перенос доказательства на исполнение |
| FV-A10 | UI отображает view без искажения, включая блочную bidi-изоляцию | наблюдаемая семантика |
| FV-A11 | Отчеты рецензентов подлинны, протокол записан (E0b) | смысл reviewed |
| FV-A12 | Корректность формальной системы правил | в E0 не используется |
| FV-A13 | Подписанный манифест импорта | принадлежность записей S |
| FV-A14 | Посредничество PEP, полнота и подлинность записей обработки | A1-1; T5(e) как «наблюдаемый вывод модели X» |
| FV-A15 | Доверенные монотонные часы на границе gate+signer | Fresh, lease, top ≤ t |
| FV-A16 | Хранилище отчетов возвращает все отчеты на digest(CC) (E0b) | невозможность скрыть отрицательную рецензию |
| FV-A17 | Корректность оконного оракула gbw относительно gb_U на полной ревизии | BoundaryOK ⇒ настоящая граница графемы |

### 17.3. Слои TCB

- **Спецификационный TCB:** определения §2–§12 и §14, предикаты Admissible, hiQ, view и формулировки теорем. Доказательство неверной формулировки ничего не гарантирует, поэтому до механизации требуются freeze и рецензия.
- **TCB модели:** gate_a и gate_b с параметрами.
- **TCB системы:**
  - assemble, хранилища S, PolicyStore, PEPStore, ReportStore;
  - кодек и криптография;
  - PEP, граница gate+signer, часы;
  - таблицы Unicode, gbw, parseT;
  - API, renderer и UI.
- **TCB доказательства:** ядро Rocq.
- **Вне TCB:** планировщик, генератор, retriever, провайдеры моделей, семантика суждений рецензентов. Их качество измеряется, а не доказывается.

## 18. Состав E0a и E0b, граница приемки E0a

**[Решение §8.10; D09; D10]**

| Компонент | E0a | E0b |
|---|---|---|
| Вход skeleton | SQ, ST, SX | без изменений |
| T payload | ⟨proc, tlang⟩ | без изменений |
| Доверенные входы | M, Π (без чтения auth), H, O, c, t | + Rv, Π.auth |
| Параметры | gbw, dec_sk, dec_tp, parseT, kid | + sig_ok |
| Выход | DQ, DT со st = Unreviewed, DW, UnitW | + st = Reviewed V; + review_negative, review_ambiguous_authority |
| view | QB, TB (MachineUnreviewed), WB | + ReviewedBy |
| Теоремы | T1′, T4 (Admissible_a, следствия), T5, T7, STAB_a, NV_a(i)–(iv), NV_sat; факультативно T4c | T1′_b, T4_b, T5_b, T7_b, STAB_b, NV_b, CONS (1)–(4), BIND |

**Граница приемки E0a как входа P3 (D10)** — механизированы в Rocq, без `Admitted` в цепочке зависимостей и с ожидаемым выводом `Print Assumptions`:
- T1′, T4 с Admissible_a, T5, T7, NV_a(i)–(iv) и NV_sat для gate_a;
- леммы рефлексии §13.5;
- отрицательные следствия N-* как леммы или как исполняемые тесты модели.

Отдельно нужна приемка реализации E0a: тесты соответствия, R1–R7, отрицательный набор, отчет о связи. Она выходит за рамки этого документа.

Для P3 не требуются: T4c, модель кодека (задача W11 плана), E0b, refinement. Non-vacuity (задача K7) в границу P3 входит. Пока E0b не принят, выпускается только явно unreviewed T, а статус «рецензировано» не показывается.

## 19. Сводка решений FORMAL_MODEL §8

| № §8 | Решение A1 (proposed) | Где | Отрицательные тесты |
|---|---|---|---|
| 1. Гранулярность K | K = манифест выпуска M, assemble по skeleton из S только для добавления; CorpusSnapshot вне E0 | §3, §16.1 | E-01…E-04 |
| 2. Фрагментные Entry | base, rlen, контекст cl/cr, att; абсолютный локатор base + off; когерентность K4 | §3.2, §3.4 | E-05…E-09 |
| 3. Anchor | поля, статус, основание; покрытие набором verified, не отозванных Anchor; поэлементная согласованность PgCoh; отзыв Anchor и записей в Π; список страниц; text fallback только по fb | §3.3, §3.5, §5, QS6 | P-01…P-11, E-14 |
| 4. Кодирование | (offset, length) в скалярах; enc, DS-метки, None, порядок множеств, версия схемы, C1–C4; алгоритмы и ключи — предложение для threat model | §2, §15 | C-01…C-06 |
| 5. Политика | данные первого порядка, deny-overrides, Unknown → Deny, Fresh, lease, отзыв в Π, t от доверенных часов | §5 | Π-01…Π-09 |
| 6. Gate+signer, PEP | verify-then-sign с текущей Π при подписи; поэлементный vu; записи PEP; проверка решения по историческому Π; контракт PEP-1…PEP-4 | §8, §16.2–§16.4 | S-01…S-08 |
| 7. Повторное использование рецензий | содержательное связывание CC без kid и Π.pid; права при каждом выпуске; отрицательные отчеты блокируют | §14.2, §14.3 | R-01…R-10 |
| 8. view, Unicode, контекст, bidi | view с группами; закрепленная U; достаточность = решение оракула; блочная изоляция Q и T; управляющие символы исходника в Q сохраняются, в целевом тексте T запрещены | §4, §12 | B-01…B-16, T-14 |
| 9. Формулировки | T1′, T4 (Admissible_a, правило независимости), T5, T7 (с кванторами по O, H, Rv), NV; freeze и рецензия | §11–§13, §20 | все |
| 10. E0a и E0b | таблица §18; граница приемки P3; CONS | §14, §18 | R-*, CONS |

Каталог тестов с идентификаторами — [A1_ANALYSIS §7](A1_ANALYSIS.md#7-каталог-отрицательных-и-конфликтных-тестов).

## 20. Процедура фиксации и рецензии

1. A1-r0 — кандидат. Независимый рецензент проверяет адекватность определений контракту по списку [A1_ANALYSIS §8](A1_ANALYSIS.md#8-вопросы-независимому-рецензенту):
   - ARCHITECTURE I1–I13, evidence-agent;
   - D03, D09, D10, A1-1…A1-5, AV-01…AV-16.
2. Замечания вносятся отдельными коммитами как A1-r1, A1-r2 и так далее. Исходная редакция и рецензия не переписываются.
3. После принятия рецензии владелец фиксирует freeze: хэш коммита, ревизию и список фиксированных формулировок. Запись делается в PROOF_PLAN и в записи решения.
4. После freeze изменение фиксированной формулировки — отдельный коммит с обоснованием и повторной рецензией затронутых пунктов.
5. Механизация ссылается на зафиксированную ревизию. Расхождение, найденное при механизации, фиксируется как замечание к A1 и не исправляется молча в коде Rocq.

## 21. Что спецификация не устанавливает

- Механизированные доказательства. Rocq не устанавливался, ни одна формулировка не компилировалась.
- Верность транскрипции факсимиле (β), метаданных (γ), смысла (δ) и юридическую действительность прав (ε).
- Релевантность выбранного фрагмента и семантическое качество перевода. Отсутствие смысловых добавлений внутри сегмента структурно не проверяется (D03, AV-06).
- Корректность реализации, refinement, свойства развертывания и изоляции, криптографическую стойкость.
- Визуальное тождество отображения цитаты отображению в исходнике (§4, п. 5).
- Достижение цели R6. E0 дает только формальное α, отказ по умолчанию, разделение типов и ограниченное невмешательство. Атрибуция, голос и интерпретация появляются в E1/E2.
