# Вклад в инструменты верификации Rust

Что проект может вернуть инструментам, которые изучил для пилота [W12](rocq/W12_STATUS.md). Состояние на 2026-12-25: репозитории прочитаны, наружу ничего не отправлено.

Вклад — побочный результат пилота, а не отдельный этап: он не должен отнимать время у P1. Сопровождать чужой бэкенд проект не берётся.

## Куда можно внести вклад

| Куда | Что | Шансы |
|---|---|---|
| **[Aeneas](https://github.com/AeneasVerif/aeneas), библиотека Lean** | модели и леммы для `Iterator::find` (в том числе у `slice::Iter`), `bool::then_some`, `Result::ok`, `usize::try_from(u64)`; оператор `?` на `Option` ([#1629](https://github.com/AeneasVerif/aeneas/issues/1629), открыт). На `e70d34e` их нет. Соседние методы уже предложены в открытых [#1544](https://github.com/AeneasVerif/aeneas/pull/1544) (`any`) и [#1573](https://github.com/AeneasVerif/aeneas/pull/1573) (`position`, `find_map`): форму брать оттуда | хорошие: README приветствует внешний вклад, крупное просит сначала обсудить |
| **[hax](https://github.com/cryspen/hax)** | сообщить: `checked_add` в библиотеке для Rocq всегда возвращает `Some` (`Core_Array_Rec_bundle_579704328.v:1441`, `main` на `9eb0656b8`) | неплохие: проект активен, но Rocq-бэкенд там экспериментальный |
| **[RefinedRust](https://plv.mpi-sws.org/refinedrust)** | отчёт о трёх функциях; возможно, спецификации std | неизвестны: правила вклада не прочитаны |
| **Aeneas, Rocq и F\*** | ошибка: `core_mem_replace x y` возвращает `(x, x)` вместо `(x, y)`; для Rocq проверено вычислением, в Lean верно | малые: бэкенды не сопровождаются ([#1116](https://github.com/AeneasVerif/aeneas/issues/1116)) |
| **Всем** | открытый отчёт W12: одни и те же функции, модель, тесты и мутанты | зависит только от нас |

## Почему не все инструменты подходят

Для самого пилота отклонены:
- **hax.** Для Lean он вызывает Charon и Aeneas. В библиотеке для Rocq, кроме `checked_add`, `usize` всегда 64-битный, а часть лемм — `Admitted`.
- **[rocq-of-rust](https://github.com/formal-land/rocq-of-rust).** Требует Rocq `>= 9.0 & < 9.1`, `usize` жёстко равен 2⁶⁴−1, в связках для `slice`, `iter` и `num` есть `Admitted` и аксиомы.
- **Creusot, Verus, Prusti, Kani, VeriFast.** Доказательство не в Rocq; понадобилась бы вторая спецификация, а [PROOF_PLAN §7](PROOF_PLAN.md#7-связь-с-продуктом) её не допускает.

## Порядок

1. Наружу от имени проекта пишет владелец или исполнитель по его явному разрешению на конкретный текст.
2. Сначала искать существующий issue или PR, затем спрашивать, затем писать код.
3. Перед отправкой повторить проверку на свежей ревизии инструмента и указать её в тексте.
4. Помощь ИИ называть прямо: так делают в PR Aeneas.
5. Aeneas и hax — под Apache-2.0. Свой код для них отдаётся на этих условиях; чужой код из Idris не отправлять.
6. Отправленное записывать сюда ссылкой.

## Черновик вопроса для Aeneas

Для [Zulip](https://aeneas-verif.zulipchat.com/) или issue. **Не отправлен.** Ссылку на Idris владелец добавляет по желанию.

> **Status of the Rocq backend, and models for `find`, `then_some` and `?` on `Option` in Lean**
>
> Hi! We plan a small pilot: verify three pure functions of a citation-checking core written in safe Rust. They look up the first entry by a 32-byte id (`iter().find`), check a span with `checked_add`, and take a sub-slice with `get(a..b)`. The specification is already mechanized in Rocq, so we started with the Rocq backend. We have read the library and run Aeneas on two of its own tests, but we have not translated our code yet.
>
> **1. Rocq.** In #1116 you wrote that the F\*, Rocq and HOL4 backends are not maintained and might be deprecated. Is that still the plan? If so, we will treat Lean as the main option. If you would still take small Rocq fixes, here is one: `core_mem_replace x y` in `backends/coq/Primitives.v` returns `(x, x)`, where the Lean model returns `(dst, src)`. `backends/fstar/Primitives.fst` has the same definition. Seen on `e70d34e`.
>
> **2. Lean.** On `e70d34e` we found no models for:
> - `Iterator::find` and its override for `slice::Iter` (#1544 and #1573 add `any`, `position` and `find_map`, but not `find`);
> - `bool::then_some` and `Result::ok`;
> - `TryFrom<u64>` for `usize`, whose body depends on the pointer width;
> - `Try` and `FromResidual` for `Option`, i.e. `?` (#1629).
>
> These all have short safe bodies in `core`. Do you prefer hand-written models in the library, or translating the bodies with Charon's `--include`? If models are welcome, we could contribute `find` and `then_some` with specs in the style of #1573, once the pilot confirms that we need them. Is anyone already working on these, or on #1629?
>
> This message was prepared with the help of an LLM and checked by a human.

Последняя строка верна, только если владелец действительно проверил текст перед отправкой.
