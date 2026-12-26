# Добавления к библиотеке и сверка перевода `admit_q`

Продолжение [LIBRARY.md](../LIBRARY.md) W12 для [задания W13](../../rocq/W13_STATUS.md). `lookup`, `quote_end`, `slice` и тела std описаны там, их перевод прежний.

## Определения

Добавления к `lib/` W12; прежние строки не менялись, это проверяет [`build.sh`](build.sh). Номера строк — как в [таблице W12](../LIBRARY.md#определения): `library/` исходников Rust, сначала nightly 2026-09-17, затем 1.100.1, одно число — строка та же; «Lean» — `backends/lean/Aeneas/Std` закреплённой Aeneas. Тела всех перечисленных функций в двух версиях совпадают.

| Вызов | Определение | Rust | Lean |
|---|---|---|---|
| `u64::checked_sub` | `U64_checked_sub`: разность в ℤ, `None`, если она отрицательна | `core/src/num/uint_macros.rs:1116` | `Scalar/CheckedOps/Sub.lean:15` — то же |
| `u64::MAX` | `core_num_U64_MAX`: 2⁶⁴ − 1 | `core/src/num/uint_macros.rs:51`, `!0` | `Scalar/Core.lean:869` — то же |
| `<`, `>` у `u64` | `scalar_ltb`: сравнение в ℤ; `x > y` — это `y < x` | язык | `Scalar/Core.lean:923` — то же |
| литерал `u8` | `%u8`: число из 0…255, иначе не проходит проверку типов | язык | — |
| `&[]` | `Array_empty` и `array_to_slice`: пустой список и те же элементы | язык | `Array/Array.lean:82`, `Array/ArraySlice.lean:23` — то же |
| `Vec::new` | `alloc_vec_Vec_new`: пустой список | `alloc/src/vec/mod.rs:464` / `470` | `Alloc/Vec.lean:82` — то же |
| `Vec::len` | `alloc_vec_Vec_len`: длина списка | `alloc/src/vec/mod.rs:3135` / `3054` | `Alloc/Vec.lean:89` — то же |
| `Vec::push` | `alloc_vec_Vec_push`: элемент в конец; отказ, если длина превысила бы `usize_max` | `alloc/src/vec/mod.rs:999` / `962`, `push_mut` — `1031` / `994`, рост — `alloc/src/raw_vec/mod.rs:516` / `524` | `Alloc/Vec.lean:167` — то же условие |
| `==` у ссылок | `Shared1A_Insts_CoreCmpPartialEqShared0B_eq`: `==` самих значений | `core/src/cmp.rs:2461` / `2452` | `Core/Cmp.lean:246` — то же |
| `Ord::cmp`, `PartialOrd::partial_cmp` у `u8` | `u8_cmp`: порядок в ℤ, у `partial_cmp` — всегда `Some` | `core/src/cmp.rs:2347` / `2338`, `2336` / `2327`; тело — `intrinsics::three_way_compare` | `Scalar/EqOrd.lean:38`, `34` — то же |
| `Ord::cmp` у `[T; N]` | `Array_Insts_CoreCmpOrd_cmp`: решает первое различие с начала, затем длина | `core/src/array/mod.rs:455` → `core/src/slice/cmp.rs:39`; для `u8` — `compare_bytes`, `slice/cmp.rs:319` / `325` | нет |

Решения, которые видны только здесь:

- **`push` мягче Rust.** Rust паникует, когда ёмкость превысила бы `isize::MAX` байтов, и прерывает программу, когда не хватило памяти; определение в обоих случаях отвечает `Ok`. Поэтому «результат — `Ok`» в целях не обещает, что памяти хватит: расход памяти вне этапа.
- **`compare_bytes`.** `[u8; 32]` в Rust сравнивает `memcmp`: байты без знака, решает первое различие. Определение идёт по байтам в том же порядке общим телом `compare` (`slice/cmp.rs:280` / `286`). Длины у массивов равны, поэтому ветвь о длине недостижима.
- **Экземпляры `Ord`, `PartialOrd`, `Eq` у `u8`** Aeneas считает встроенными и в шаблон не пишет. В них только поля, которые объявляет `gen/IdrisEvidenceCore_Types.v`. Поле `assert_fields_are_eq` — проверка для компилятора с пустым телом (`core/src/cmp.rs:371`, `Core/Cmp.lean:24`); в списке задания его не было.
- **Лишнее в шаблоне.** `Eq::assert_fields_are_eq` по умолчанию и `panic_in_cleanup` шаблон требует, но `gen/IdrisEvidenceCore_Funs.v` их не вызывает, поэтому определений для них нет.

## Векторы

[`vectors/VectorsAdmitQ.v`](vectors/VectorsAdmitQ.v) вычисляет в Rocq 719 строк `vectors.txt`, [`vectors/vectors.rs`](vectors/vectors.rs) пересчитывает каждую вызовами std. [`build.sh`](build.sh) требует побайтного совпадения и заодно повторяет на этой библиотеке [833 строки W12](../LIBRARY.md#векторы).

- `checked_sub`, `<`, `>`: все пары тех же 12 чисел, что в W12, от 0 до 2⁶⁴ − 1.
- `u64::MAX`; литералы `u8` 0, 15 и 255; `&[]` — длина и первый `next`.
- `Vec`: `new` и от 0 до 40 вызовов `push` — длина и порядок элементов.
- `cmp` и `partial_cmp` у `u8`: все пары из 0, 1, 127, 128, 255.
- `cmp` у `[u8; 32]`: различие в одном или двух местах от первого байта до последнего, в том числе с противоположными ответами, и байты по обе стороны от 127.
- `==` у ссылок: значения в разных местах памяти, `u8` и `[u8; 32]`.

Отказ `push` вектором не проверен: для него нужен список длиной 2⁶⁴ − 1. Поле `assert_fields_are_eq` тоже не проверено: `gen/` его не вызывает.

## Ветви перевода

Сверено чтением `gen/IdrisEvidenceCore_Funs.v` с исходником среза. «Недостижима» — утверждение о переводе, его доказывают цели.

Общее для всех строк:

- Обход `for x in l.iter()` — цикл `…_loop` по остатку списка: `next` вернул `None` — конец обхода, иначе шаг и вызов с остатком. Запас исчерпан → `Fail_ OutOfFuel`; эту ветвь добавил ключ `-use-fuel`.
- Вложенный цикл получает запас внешнего, уменьшенный на 1. Поэтому запас в целях — сумма длин, а не одна длина.
- `a && b` — `if a then b else Ok false`, порядок вычисления сохранён.
- Обёртки `Time`, `EvId` и другие с одним полем в переводе — само поле. `==` у них — сравнение чисел или 32 байтов.

| Функция | Исходник | Перевод |
|---|---|---|
| `Op::code` | 16 ветвей, коды 0–15 | те же пары |
| `selected` | `None` → `true`; `Some(sel)` → `sel == rev` | то же |
| `Pat::matches` | `Any` → `true`; `OneOf`: совпадение → `return true`, конец → `false` | то же |
| `Pat::matches_option` | `(Any, _)`, `(OneOf, Some)`, `(OneOf, None)` | вложенный `match`, те же три исхода |
| `Rule::matches` | шесть сравнений: subj, obj, op, ter, pur, prv | тот же порядок, `false` на первом несовпадении |
| `Rule::active` | `from <= t && t < until` | то же |
| `revoked` | `y == x && since <= t` → `return true`; конец → `false` | то же |
| `eval` | отзыв объекта → `DenyRevoked` | то же |
| | правило подходит и действует: `Deny` → `return DenyRule`; `Allow` → `withdrawn` или `live` | то же. Поля `rq` переданы циклу по одному, и на каждом шаге из них собирается та же `Req` |
| | после цикла: `live`, затем `withdrawn`, иначе `Unknown` | то же |
| `sooner` | `t < x && x < cap` → `x`, иначе `cap` | вложенный `if`, те же исходы |
| `next_revocation` | `v = sooner(t, v, since)` при `y == x` | новое `v` передано следующему шагу |
| `lease` | `checked_add`: `None` → `u64::MAX` | то же |
| | у подходящего правила: `from`, `until`, отзывы основания | тот же порядок; цикл возвращает и `rq` без изменений |
| | в конце отзывы объекта | то же |
| `lease_q` | `lease`, отзывы записи, отзывы каждого из `used` | то же |
| `window` | `cl`, `txt`, `cr` по очереди; `sot`: `\|cl\| == base` | три вызова `append`; `usize as u64` — приведение, отказ недостижим |
| `ends_revision` | `rlen` нет → `false`; переполнение любой из двух сумм → `false`; `rlen == hi` | то же |
| `bstat` | переполнение `i + \|cl\|` и `Err` от `try_from` → `Unknown` | то же, обе ветви недостижимы при `i ≤ \|txt\|` и окне, которое помещается |
| | `Some(true)` → `Yes`, `Some(false)` → `No`, `None` → по `confirmed` | то же |
| `confirmed` | переполнение `base + i` → `false`; `*q == position` → `return true`; конец → `false` | то же |
| `live` (страницы) | `st` — `Verified`, нет отзыва, `rev`, `fac` | то же; `matches!` — `match` с тремя ветвями |
| `contains` | `checked_sub`: `None` → `false`, `Some(d)` → `d < len` | то же |
| `overlaps` | `off <= start` → `contains(…, start)`, иначе `off < end && len > 0` | то же |
| `page_at` | первая подходящая страница; та же → `continue`; другая → `return None` | то же |
| `pages` | `while p < end`; `page_at(…)?`; повтор последней страницы не добавляется; `checked_add(1)?` | то же, `if !repeated` записан обратными ветвями. `None` от `checked_add` недостижим: `p < end` |
| `less` | `cmp` — `Less` | `match` с тремя ветвями |
| `next_address` | `after && better` → `best = a.aid` | то же; рядом с `after` и `better` передаётся сам `a` без изменений |
| `addresses` | `while let Some(a)`: `push`, `last = Some(a)` | то же, `last` — ответ `next_address` |
| `cover` | `live && overlaps` → `push` с четырьмя полями | то же, затем `pages` и `addresses` от одного списка |
| `append` | `push` каждого скаляра | то же |
| `page_claim` | страниц не просили → `NoClaim`, срок с пустым `used` | то же |
| | страницы найдены → `Verified`; нет и есть `fallback` → `TextOnly`; иначе `None` | то же, срок вычислен до разбора |
| `admit_q` | QS1–QS7 | тот же порядок и те же причины |
| | `match` по двум `bstat`: `No` с любой стороны, затем `Unknown`, затем продолжение | семь ветвей: при `No` слева правая сторона не разбирается; исходы те же |
| | `(Some(start), Some(stop))`, иначе `BadSpan` | два вложенных `match`, оба `None` дают `BadSpan` |

`Vec::push` отказывает, если длина превысила бы `usize_max`. В `window` это исключает посылка о длине окна, в остальных местах — длины входа.

Пропущенных ветвей, заглушек и аксиом в `gen/IdrisEvidenceCore_Funs.v` и `gen/IdrisEvidenceCore_Types.v` нет.
