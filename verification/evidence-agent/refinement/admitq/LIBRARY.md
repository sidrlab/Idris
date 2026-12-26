# Добавления к библиотеке и сверка перевода `admit_q`

Продолжение [LIBRARY.md](../LIBRARY.md) W12 для [задания W13](../../rocq/W13_STATUS.md). `lookup`, `quote_end`, `slice` и тела std описаны там, их перевод прежний.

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
| | `match` по двум `bstat`: `No` с любой стороны, затем `Unknown`, затем продолжение | девять пар разобраны по одной, исходы те же |
| | `(Some(start), Some(stop))`, иначе `BadSpan` | два вложенных `match`, оба `None` дают `BadSpan` |

`Vec::push` отказывает, если длина превысила бы `usize_max`. В `window` это исключает посылка о длине окна, в остальных местах — длины входа.

Пропущенных ветвей, заглушек и аксиом в `gen/IdrisEvidenceCore_Funs.v` и `gen/IdrisEvidenceCore_Types.v` нет.
