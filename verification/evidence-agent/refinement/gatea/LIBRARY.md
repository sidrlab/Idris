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
