# Вклад в инструменты верификации Rust

Что проект может вернуть инструментам, которые изучил для пилота [W12](rocq/W12_STATUS.md). Состояние на 2026-12-25: репозитории прочитаны, наружу ничего не отправлено.

Вклад — побочный результат пилота, а не отдельный этап: он не должен отнимать время у P1. Сопровождать чужой бэкенд проект не берётся.

## Куда можно внести вклад

| Куда | Что | Шансы |
|---|---|---|
| **[Aeneas](https://github.com/AeneasVerif/aeneas), библиотека Lean** | модели и леммы для `Iterator::find` (в том числе у `slice::Iter`), `bool::then_some`, `Result::ok`, `usize::try_from(u64)`; оператор `?` на `Option` ([#1629](https://github.com/AeneasVerif/aeneas/issues/1629), открыт). На `e70d34e` их нет. Для `find` одной модели мало: Aeneas отвергает его сигнатуру ([#1227](https://github.com/AeneasVerif/aeneas/issues/1227), открыт; [SCOUT](refinement/SCOUT.md#разрыв-1-iteratorfind)). Соседние методы уже предложены в открытых [#1544](https://github.com/AeneasVerif/aeneas/pull/1544) (`any`) и [#1573](https://github.com/AeneasVerif/aeneas/pull/1573) (`position`, `find_map`): форму брать оттуда | хорошие: README приветствует внешний вклад, крупное просит сначала обсудить |
| **[hax](https://github.com/cryspen/hax)** | сообщить: `checked_add` в библиотеке для Rocq всегда возвращает `Some` (`Core_Array_Rec_bundle_579704328.v:1441`, `main` на `9eb0656b8`) | неплохие: проект активен, но Rocq-бэкенд там экспериментальный |
| **Aeneas, общая часть** | сообщить о двух отказах в циклах, минимальные примеры — [ниже](#отказы-aeneas-из-125). Одинаковы для Rocq и Lean, второй сам просит завести issue | хорошие; искать существующий issue ещё не начинали |
| **Aeneas, внутреннее представление** | поддержать выгрузку чистого представления ([#1680](https://github.com/AeneasVerif/aeneas/issues/1680), открыт, есть прототип) и показать на ней внешнюю печать в Rocq — «малый мост» W12 | неизвестны: ответа мейнтейнеров нет |
| **Aeneas, Rocq и F\*** | ошибка: `core_mem_replace x y` возвращает `(x, x)` вместо `(x, y)`; для Rocq проверено вычислением, в Lean верно. Ошибка: переменная Rust с именем `at` печатается без изменений, а это ключевое слово Rocq — `Definition keyword (at : u64)` не разбирается | малые: бэкенды не сопровождаются ([#1116](https://github.com/AeneasVerif/aeneas/issues/1116)) |
| **Всем** | открытый [отчёт W12](reviews/w12/AUDIT.md): функции, модель, тесты и мутанты от Rust до опровержения | зависит только от нас |

### Отказы Aeneas из 12.5

Получены на закреплённых версиях (Charon 0.1.322, Aeneas `2e3d448`) при подготовке мутантов. Aeneas завершается с кодом 1, но пишет частичные файлы: вместо тела функции в них `admit`.

```rust
// interp/InterpReduceCollapse.ml:781: "found a loan and its corresponding borrow in the same
// region abstraction"
pub fn last_ref(xs: &[u64], y: u64) -> Option<&u64> {
    let mut found = None;
    for x in xs.iter() { if *x == y { found = Some(x); } }
    found
}

// interp/InterpReduceCollapse.ml:1151: "Internal error, please file an issue"
pub fn last_rev(xs: &[u64], y: u64) -> Option<&u64> {
    for x in xs.iter().rev() { if *x == y { return Some(x); } }
    None
}
```

Ещё одна форма `slice` с `?` внутри `while` отвергнута с «Early returns inside of loops are not supported yet» (`PrePasses.ml:575`). Восемь меньших примеров с `?` в цикле переводятся, поэтому причина не найдена и сообщать пока нечего.

## Разобранные инструменты

Прочитаны репозитории и документация, ничего не собиралось. Кандидаты W12 — Aeneas → Rocq и Aeneas → Lean, они описаны в [задании](rocq/W12_STATUS.md#выбор-пути).

**Rust → доказатель**

| Инструмент | Вывод для W12 |
|---|---|
| [RefinedRust](https://gitlab.mpi-sws.org/lgaeher/refinedrust-dev), `16087d8` | запасной. Доказательство проверяет Rocq, на нашу модель можно ссылаться. Но нужны аннотации в исходнике и ровно Rocq 9.2.0; `usize` только 64-битный (`theories/refinedrust/radium/int_type.v:157`); нет спецификаций `Iterator::find`, `get` по диапазону, `then_some`, `Result::ok`; `slice::Iter::next` и `Option::branch` приняты без доказательства; гарантируется отсутствие UB и паники, завершение в статье не заявлено |
| [rocq-of-rust](https://github.com/formal-land/rocq-of-rust), `d2213a7` | нет. Слой `simulate` не умеет циклы (`simulate/M.v:341`, `TodoLoop`); `slice::Iter`, `get` по диапазону, `checked_add` и `?` на `Option` не доказаны; 17 `Axiom` и `Parameter` в `M.v`; только Rocq 9.0 и nightly 2025-12-07 |
| [hax](https://github.com/cryspen/hax) → Rocq, `9eb0656b8` | нет. `checked_add` всегда `Some`, `usize` всегда 64-битный, часть лемм — `Admitted`. Для Lean hax сам вызывает Aeneas |
| [Kani](https://github.com/model-checking/kani) | не доказательство соответствия, а отдельная проверка кода в P1 ([#94](https://github.com/sidrlab/Idris/issues/94)) |
| Creusot, Verus, Prusti, VeriFast | нет. Понадобилась бы вторая спецификация, а [PROOF_PLAN §7](PROOF_PLAN.md#7-связь-с-продуктом) её не допускает |

**Rocq → код**

| Инструмент | Вывод |
|---|---|
| [CertiRocq](https://github.com/CertiRocq/certirocq) (прежде CertiCoq) | компилирует в C и WebAssembly, не в Rust |
| [Peregrine](https://github.com/peregrine-project/peregrine-tool) | печатает Rust: стирание типов доказано, печать нет; Rocq 9.1.1; числа — Peano или непроверенные подмены |
| [Crane](https://github.com/bloomberg/crane) | C++, экспериментальный |

Ядро этим не заменяется: у модели `nat` и списки вместо `u64` и `&[char]`. Полезное применение — исполняемый эталон для дифференциальных тестов на больших числах, где `nat` в Rocq не считается; начать с обычной экстракции в OCaml. Вопрос к K.5.

**Другой язык ядра.** Для C есть VST, RefinedC и CompCert (лицензия некоммерческая), для C++ — BRiCk, для Zig зрелого инструмента не нашлось. Ядро остаётся на Rust: в C пришлось бы доказывать ещё и работу с памятью, а вызов из Rust потребовал бы `unsafe`. Контракты самого Rust (`core::contracts`) [нестабильны](https://github.com/rust-lang/rust/issues/128044) и проверяют условия при выполнении, а не доказывают.

**Свой мост.** Полный транслятор не делаем. Малый мост — печать в Rocq поверх представления Aeneas — третий путь W12.

## Опыт SRES

Программа [SRES](https://github.com/Sidrlabs/sres) уже прошла этот путь: случай CS001 и [PR №1 в rocq-skills](https://github.com/LLM4Rocq/rocq-skills/pull/1), открыт с 2026-12-12, ответа пока нет. Что из него взять:

- **Аудит допущений — по скомпилированным объектам.** Поиск по тексту давал ложное «чисто»: пропускал файлы из одних аксиом и импортированные допущения ([ASA-F02](https://github.com/Sidrlabs/sres/blob/main/research/FINDINGS.md)). Проверенный исход — не только «да» и «нет», но и «не определено».
- **Свой инструмент тоже ошибается** (ASA-F11): независимая рецензия нашла ошибки в эталонах и в первом исправлении.
- **Форма вклада:** минимальный пример, точные ревизии, раздел об ограничениях, прямое указание на помощь ИИ.
- **Сначала проверить, жив ли проект.** Репозиторий `rocq-skills` последний раз обновлялся 2026-04-02.

## Порядок

1. Наружу от имени проекта пишет владелец или исполнитель по его явному разрешению на конкретный текст.
2. Сначала искать существующий issue или PR, затем спрашивать, затем писать код.
3. Перед отправкой повторить проверку на свежей ревизии инструмента и указать её в тексте.
4. Помощь ИИ называть прямо: так делают в PR Aeneas.
5. Перед работой проверить, когда проект последний раз принимал внешний вклад.
6. Aeneas и hax — под Apache-2.0. Свой код для них отдаётся на этих условиях; чужой код из Idris не отправлять.
7. Отправленное записывать сюда ссылкой.

## Черновик вопроса для Aeneas

Для [Zulip](https://aeneas-verif.zulipchat.com/) или issue. **Не отправлен.** Ссылку на Idris владелец добавляет по желанию.

> **Status of the Rocq backend, and models for `find`, `then_some` and `?` on `Option` in Lean**
>
> Hi! We plan a small pilot: verify three pure functions of a citation-checking core written in safe Rust. They look up the first entry by a 32-byte id (`iter().find`), check a span with `checked_add`, and take a sub-slice with `get(a..b)`. The specification is already mechanized in Rocq, so we started with the Rocq backend. We have translated the three functions with `2e3d448`. The span check and the sub-slice go through with both backends, except the body of `Result::ok` ("There should be no bottoms in the value"). The lookup does not: the signature of `slice::Iter::find` is rejected, as in #1227.
>
> **1. Rocq.** In #1116 you wrote that the F\*, Rocq and HOL4 backends are not maintained and might be deprecated. Is that still the plan? If so, we will treat Lean as the main option. If you would still take small Rocq fixes, here is one: `core_mem_replace x y` in `backends/coq/Primitives.v` returns `(x, x)`, where the Lean model returns `(dst, src)`. `backends/fstar/Primitives.fst` has the same definition. Seen on `e70d34e`.
>
> **2. Lean.** On `e70d34e` we found no models for:
> - `Iterator::find` and its override for `slice::Iter` (#1544 and #1573 add `any`, `position` and `find_map`, but not `find`, whose signature also needs #1227);
> - `bool::then_some` and `Result::ok`;
> - `TryFrom<u64>` for `usize`, whose body depends on the pointer width;
> - `Try` and `FromResidual` for `Option`, i.e. `?` (#1629).
>
> These all have short safe bodies in `core`. Do you prefer hand-written models in the library, or translating the bodies with Charon's `--include`? The bodies of `then_some`, `try_from` and `?` translated fine for us with `--include`. If models are still welcome, we could contribute `then_some` and `Result::ok` with specs in the style of #1573. Is anyone already working on these, or on #1629?
>
> **3. An external printer.** If the Rocq backend goes away, we would consider a small Rocq printer outside your repository. Would you accept an opt-in export of the pure IR, as asked in #1680?
>
> This message was prepared with the help of an LLM and checked by a human.

Последняя строка верна, только если владелец действительно проверил текст перед отправкой.
