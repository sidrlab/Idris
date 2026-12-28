# Добавления к библиотеке и сверка перевода `gate_a`

Продолжение [LIBRARY.md](../LIBRARY.md) W12 и [LIBRARY.md](../admitq/LIBRARY.md) W14 для [задания W15](../../rocq/W15_STATUS.md). `admit_q` и всё, что она вызывает, описаны там, их перевод прежний.

## Определения

Добавления к `lib/` W14; прежние строки не менялись, это проверяет [`build.sh`](build.sh). Номера строк — как в [таблице W12](../LIBRARY.md#определения): `library/` исходников Rust, сначала nightly 2026-09-17, затем 1.100.1, одно число — строка та же; «Lean» — `backends/lean/Aeneas/Std` закреплённой Aeneas. Тела всех перечисленных функций в двух версиях совпадают.

| Вызов | Определение | Rust | Lean |
|---|---|---|---|
| `==` у `u64` | `U64_Insts_CoreCmpPartialEqU64_eq`, экземпляр `core_cmp_PartialEqU64`: равенство в ℤ | `core/src/cmp.rs:2185` / `2176`, `*self == *other` | `Scalar/EqOrd.lean:17` — то же |
| `==` у `char` | `Char_Insts_CoreCmpPartialEqChar_eq`: равенство номеров скаляров | та же строка: один макрос на все примитивные типы | нет |
| `==` у `bool` | `Bool_Insts_CoreCmpPartialEqBool_eq`: равенство | та же строка | `Core/Cmp.lean:238` — то же |
| `[T]::get(i)` с `i: usize` | экземпляр `core_slice_index_SliceIndexUsizeSliceInst`: `Some` ⇔ `i < len`, элемент i | `core/src/slice/mod.rs:574`, `slice/index.rs:183` | `Slice.lean:581`, `s[i]?` — то же |

- **`get` сначала сравнивает `i` с длиной,** как std, и только потом берёт элемент. Поэтому большой индекс не переводится в `nat`, и края у 2⁶⁴ − 1 вычислимы.
- **Экземпляр `core_cmp_PartialEqU64`** Aeneas считает встроенным и в шаблон не пишет, как у `u8` в W12.

## Векторы

[`vectors/VectorsGateA.v`](vectors/VectorsGateA.v) вычисляет в Rocq 252 строки `vectors.txt`, [`vectors/vectors.rs`](vectors/vectors.rs) пересчитывает каждую вызовами std. [`build.sh`](build.sh) требует побайтного совпадения и заодно повторяет на этой библиотеке [833 строки W12](../LIBRARY.md#векторы) и [719 строк W14](../admitq/LIBRARY.md#векторы).

- `==` у `u64` через `PartialEq`: все пары тех же 12 чисел, что в W12, от 0 до 2⁶⁴ − 1.
- `==` у `char`: края 𝕊 и суррогатов и скаляры, равные в младшем байте или в младших 16 битах.
- `==` у `bool`: все четыре пары.
- `get(i)`: тексты из 0, 1, 3 и 4 скаляров, индексы от 0 до 5, 2³², 2³² + 1, 2⁶³ и 2⁶⁴ − 1.

## Ветви перевода

Сверено чтением `gen/IdrisEvidenceCore_Funs.v` с исходником среза, только новые определения: 42 функции и 8 типов. Остальные 70 и 55 — с тем же текстом, что в `admitq/gen/`. «Недостижима» — утверждение о переводе, его доказывают цели.

Обходы, запас, `a && b` и обёртки — как в [W14](../admitq/LIBRARY.md#ветви-перевода), `?` — как в [W12](../LIBRARY.md#ветви-перевода). Кроме того:

- `if !a || b { return X }` записано обратными ветвями: `if a then (if b then X else …) else X`. Порядок вычисления тот же, `b` не вычисляется при ложном `a`.
- Код после цикла стоит в его ветви `None`. Поэтому в `well_formed` запас `anchored` — остаток после обхода записей, а не исходный.
- Запись, кадр и политику перевод местами передаёт по полям и собирает заново. Все поля стоят на своих местах: 10 у `Entry` в `attested`, 7 у каждого `Frame` в `overlap_agrees`, 9 у `Policy` в `gate_a`.

| Функция | Исходник | Перевод |
|---|---|---|
| `==` у `ObjId`, `RuleId`, `PropId` | выведено `derive(PartialEq)` | сравнение единственного поля: 32 байта у `ObjId`, число у двух других |
| `Option::is_some`, `is_none` | `matches!(*self, Some(_))`; `!self.is_some()` | `match`; `negb` от `is_some` |
| `listed` | `y == x` → `return true`; конец → `false` | то же, `==` у ссылок |
| `valid_policy` | `delta == 0`, затем `checked_add(…).is_none()` → `false` | вложенный `if`, тот же порядок |
| | `listed(&seen, …)`, затем `until <= from` → `return false`; иначе `push`; конец → `true` | то же |
| `valid_skeleton` | `len() as u64 > n_max` → `false` | то же; отказ приведения недостижим |
| | `pid` из `Quote` или `Unknown`; повтор → `return false`; иначе `push`; конец → `true` | то же |
| `decide` | `Quote` → `admit_q`; `Unknown` → `pid` и `tag`, `body` отброшено; `push` | то же |
| `gate_a` | `sk` нет → `MalformedUnit` | то же |
| | `well_formed`, `valid_policy`, `contains`, `valid_skeleton`: первая ложная → `Withheld` со своей причиной | четыре вложенных `if` в том же порядке, те же причины |
| | заголовок из пяти полей и `decide` | сначала `decide`, затем заголовок; у него нет вычислений |
| `well_formed` | `frames` вернула `None` → `false` | то же |
| | `!attested(…)` → `return false`; после обхода `anchored` | то же |
| `frames` | `frame(e)?`; `!joins(…)` → `return None`; `push`; конец → `Some(out)` | то же |
| `frame` | `checked_sub(…)?`, два `checked_add(…)?` | то же; отказы трёх приведений длин недостижимы |
| | `!within(hi, rlen)` → `None`; окно собирается последним | то же |
| `within` | `None` → `true`; `Some(rlen)` → `end <= rlen` | то же |
| `joins` | `id` равны → `return false`; `rev` равны и не `coherent` → `return false`; конец → `true` | то же |
| `coherent` | пять условий: `obj`, `rlen`, два `within`, `overlap_agrees` | тот же порядок, `false` на первом ложном |
| `agree` | `(Some, Some)` → `x == y`, иначе `true` | вложенный `match`, те же исходы |
| `overlap_agrees` | `start` — большее из `lo`, `end` — меньшее из `hi` | то же |
| | `while p <= end`; не согласны скаляры, затем ответы → `return false` | то же; при несогласных скалярах `ask` не вызывается |
| | `checked_add(1)`: `None` → `return true`; иначе следующая позиция; конец → `true` | то же |
| `place` | `checked_sub(…)?`; `Err` от `try_from` → `None` | то же; `Err` недостижима: на 64 битах `try_from` — одно приведение |
| `at` | `get(place(…)?)?`, затем `Some(*x)` | то же |
| `ask` | `boundary(…, place(…)?)` | то же |
| `attested` | `!in_text(…)`, затем `denied(…)` → `return false`; конец → `true` | то же |
| `in_text` | `checked_sub`: `None` → `false`, `Some(d)` → `d <= len` | то же; отказ приведения недостижим |
| `denied` | `rev`, `lo <= p`, `p <= hi`, ответ `Some(false)` → `return true`; конец → `false` | вложенные `if`; `matches!` — `match`, который рядом с ответом возвращает и остаток списка без изменений |
| `anchored` | `listed(…)`, затем `!supported(…)` → `return false`; `push`; конец → `true` | то же |
| `supported` | `len == 0` → `false`; `checked_add`: `None` → `false` | то же |
| | у кадра той же `rev`: `!within(end, rlen)` → `return false`, иначе `found = true`; конец → `found` | то же; новое `found` передано следующему шагу |

Отказ `Vec::push` по определению библиотеки в новых функциях недостижим: `seen`, `out` и список ответов не длиннее списка, который обходит цикл. Предел самого Rust, `isize::MAX` байтов, меньше ([W14](../admitq/LIBRARY.md#определения)), и к этим спискам он тоже относится.

Пропущенных ветвей, заглушек и аксиом в `gen/IdrisEvidenceCore_Funs.v` и `gen/IdrisEvidenceCore_Types.v` нет.
