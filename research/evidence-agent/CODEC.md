# Кодирование E0a. Схема σ

Проект байтового формата для W11 ([DECISION §50](../../docs/architecture-v0.2/DECISION.md#50-2026-12-19--приоритет-математической-модели-e0)) к [A1-r5 §2](A1_SPECIFICATION_R5_CANDIDATE.md#2-базовые-носители) и [§15](A1_SPECIFICATION_R5_CANDIDATE.md#15-каноническое-кодирование-дайджесты-подписи). Здесь целиком задан байтовый формат одной схемы. Таблицы однозначно определяют байты каждого кодируемого значения E0a, формулы C1–C5 и ENC — предмет доказательства. Основания выбора, открытые решения для ядра P1 и проверка инстанцируемости — в [анализе](codec-review/README.md).

## Параметры

| Параметр | Смысл | Условие | Рабочее значение |
|---|---|---|---|
| `n` | номер схемы, `schema` в §15 | `n < 2^64` | 1 |
| `ℓ` | длина дайджеста в байтах, `ℓ_H` в §2 | `2·ℓ + 18 < 2^64` | 32 |
| `Hash` | функция из `Bytes` в строки ровно из `ℓ` байтов | — | SHA-256 |

SHA-256 и `ℓ = 32` утверждены [DECISION §40](../../docs/architecture-v0.2/DECISION.md#40-2026-12-12--p0-design-закрыт). Формулы ниже относятся к любой σ, параметры которой удовлетворяют условиям. Условие на `ℓ` нужно [кадру SQ](#элемент-skeleton). Его тело занимает до `2·ℓ + 18` байтов, а длина тела записывается восемью байтами. Положительность `ℓ` не требуется.

Порядок полей, номера конструкторов, теги и метки из таблиц ниже — постоянные схемы. Все значения одного вычисления относятся к одной σ. Схема закрепляет также `N_max`, версию Unicode с реализацией `gbw`, формат ответа для `parseT`, единицу `Time` и толкование скалярных идентификаторов. На байты и законы кодека они не влияют. Они закрепляются до выпуска первого объекта с этим `n`, их изменение, как и изменение KnownTags, требует нового `n`. Новое значение идентификатора добавляется при том же `n`, смысл прежних не меняется.

## Байты и область Enc

`‖` — конкатенация строк байтов. `BE_k(x)` при `x < 256^k` — запись числа `x` ровно `k` байтами, старший байт первый. `<_lex` — лексикографический порядок строк байтов, собственный префикс меньше своего продолжения. `valid` и `utf8len` определены в §2.

| Вид | `enc(v)` | `Enc(v)` |
|---|---|---|
| `u64` | `BE_8(v)` | `v < 2^64` |
| `dig` | `BE_ℓ(v)`, без длины | `v < 2^(8·ℓ)` |
| `Bytes` | `BE_8(length(v)) ‖ v` | `length(v) < 2^64` |
| `Text` | `BE_8(utf8len(v)) ‖ utf8(v)` | `valid(v) ∧ utf8len(v) < 2^64` |
| `list T` | `BE_8(length(v)) ‖ enc(v[0]) ‖ enc(v[1]) ‖ …` | `length(v) < 2^64` и `Enc` каждого элемента |
| `set T` | как у `list T` | как у `list T`, элементы [строго возрастают](#порядок-множеств) |
| `T₁ × T₂`, запись | поля по порядку, без имён и разделителей | `Enc` каждого поля |
| сумма | байт [номера конструктора](#номера-конструкторов) `‖` аргументы по порядку | `Enc` каждого аргумента |
| `SItem` | [кадр](#элемент-skeleton) | [ниже](#элемент-skeleton) |

`u64` — вид чисел, длин, `Time` и скалярных идентификаторов, `dig` — вид дайджестов и контентных адресов. Разбиение идентификаторов на эти два вида задано в §2. Условия `Enc` по всем вложенным полям вместе дают Опр. 15.2. Вне `Enc` функция `enc` продолжена до тотальной произвольно, законы кодека от продолжения не зависят.

**UTF-8.** `utf8(x)` — конкатенация `utf8(c)` по скалярам текста, `÷` — деление нацело.

| Скаляр | Байты `utf8(c)` |
|---|---|
| `c < 0x80` | `c` |
| `c < 0x800` | `0xC0 + c÷2^6`, `0x80 + c mod 2^6` |
| `c < 0x10000` | `0xE0 + c÷2^12`, `0x80 + (c÷2^6) mod 2^6`, `0x80 + c mod 2^6` |
| иначе | `0xF0 + c÷2^18`, `0x80 + (c÷2^12) mod 2^6`, `0x80 + (c÷2^6) mod 2^6`, `0x80 + c mod 2^6` |

`valid` исключает суррогаты и числа от `0x110000`. U+0000, U+FEFF и несимволы Unicode кодируются как любой другой скаляр. Текст не нормализуется, знаки не удаляются.

### Порядок множеств

Множеств в E0a три. Для соседних элементов `x`, `y` требуется

- в `M.E` и `M.A` — `enc(x) <_lex enc(y)`,
- в `anchors` конструктора `Verified` — `x < y` в порядке §1.4. По C5 он совпадает с порядком кодировок.

Повтор элемента нарушает строгое возрастание. Остальные последовательности, включая `att`, `rules`, четыре списка отзывов, `auth`, `pay`, `O`, `H`, `items`, `pages` и `segs`, — списки. Их порядок и повторы сохраняются.

### Элемент skeleton

```text
enc(SQ⟨pid,ev,off,len,preq⟩) = BE_8(0) ‖ BE_8(pid) ‖ enc_Bytes(enc(ev) ‖ enc(off) ‖ enc(len) ‖ enc(preq))
enc(ST⟨pid,qref⟩)            = BE_8(1) ‖ BE_8(pid) ‖ enc_Bytes(enc(qref))
enc(SX⟨pid,g,body⟩)          = BE_8(g) ‖ BE_8(pid) ‖ enc_Bytes(body)

KnownTags = {0, 1}
Enc(SX⟨pid,g,body⟩) ⇔ pid < 2^64 ∧ g < 2^64 ∧ g ∉ KnownTags ∧ length(body) < 2^64
```

`enc_Bytes` — строка `Bytes` таблицы. Для SQ и ST `Enc` требует `Enc` каждого поля. `pid` стоит в кадре и в теле не повторяется. Тело SX хранится без толкования. Ниже — кодировка skeleton `sk₁` из [§13.5](A1_SPECIFICATION_R5_CANDIDATE.md#135-non-vacuity-и-вспомогательные-леммы) при `ℓ = 32`, 121 байт.

```text
0000000000000001                                    uid = 1
0000000000000002                                    два элемента
0000000000000000 0000000000000001 0000000000000031  SQ, pid = 1, в теле 49 байтов
  00…01                                             ev = 1, 32 байта
  0000000000000000 0000000000000001 00              off = 0, len = 1, preq = None
0000000000000001 0000000000000002 0000000000000008  ST, pid = 2, в теле 8 байтов
  0000000000000001                                  qref = 1
```

## Реестр типов

Порядок полей совпадает с определениями A1-r5 и записями Rocq. Типы нерекурсивны, поэтому глубина вложения ограничена.

| Тип | Определение, имя Rocq | Поля по порядку |
|---|---|---|
| `Entry` | 3.2, `Types.Entry` | `id: dig, rev: dig, rlen: Option u64, obj: dig, base: u64, txt: Text, cl: Text, cr: Text, att: list u64, orig: dig` |
| `Basis` | 3.3, `Types.AnchorBasis` | `method: u64, reviewer: Option u64, prov: dig` |
| `Anchor` | 3.3, `Types.Anchor` | `aid: dig, rev: dig, off: u64, len: u64, fac: dig, page: u64, label: Text, st: AnchorStatus, basis: Basis` |
| `Manifest` | 3.4, `Types.Manifest` | `schema: u64, E: set Entry, A: set Anchor` |
| `Rule` | 5.1, `PolicyTypes.Rule` | `rid: u64, eff: Effect, subj: Pat u64, obj: Pat dig, ter: Pat u64, pur: Pat u64, op: Op, prv: Pat u64, basis: u64, from: u64, until: u64` |
| `AuthEntry` | 14.1, `PolicyTypes.AuthEntry` | `reviewer: u64, key: dig, proto: dig, tl: Pat u64, from: u64, until: u64, revoked: Option u64` |
| `Policy` | 5.1, `PolicyTypes.Policy` | `pid: dig, iss: u64, Δ: u64, rules: list Rule, rvb: list (u64 × u64), rvo: list (dig × u64), rve: list (dig × u64), rva: list (dig × u64), auth: list AuthEntry` |
| `Context` | 6.1, `W2Types.RequestContext` | `subj: u64, ter: u64, pur: u64, loc: u64, sel: Option dig` |
| `RawUnit` | 7.1, `W2Types.RawUnit` | `sb: Bytes, pay: list (u64 × Bytes)` |
| `PageRequest` | 7.1, `W2Types.PageRequest` | `fac: dig, fb: Bool` |
| `Sk` | 7.1, `W2Types.Sk` | `uid: u64, items: list SItem` |
| `TP` | 7.1, `W2Types.TP` | `proc: dig, tlang: u64` |
| `Record` | 8.1, `W2Types.PepRecord` | `rid: dig, op: Op, subj: u64, obj: dig, ter: u64, pur: u64, aoff: u64, len: u64, tlang: u64, gl: Option dig, prov: u64, mver: u64, reqd: dig, resp: Bytes, top: u64, ppid: dig` |
| `Seg` | 9.1, `W2Types.Seg` | `off: u64, len: u64, tgt: Text` |
| `QuoteOut` | 9.1, `W2Types.QuoteOut` | `pid: u64, txt: Text, ev: dig, off: u64, len: u64, rev: dig, obj: dig, orig: dig, aoff: u64, kid: dig, ppid: dig, page: PageSt, vu: u64` |
| `TransOut` | 9.1, `W2Types.TransOut` | `pid: u64, qref: u64, rev: dig, aoff: u64, len: u64, tlang: u64, segs: list Seg, st: TSt, rid: dig, prov: u64, mver: u64, gl: Option dig, vu: u64` |
| `Item` | 9.1, `W2Types.Item` | `pid: u64, κ: Kind, d: Decision` |
| `Header` | 9.1, `W2Types.Header` | `uid: u64, kid: dig, ppid: dig, c: Context, t: u64` |

`AuthEntry` входит в `Enc(Π)` уже в E0a, так как `WF_Π` проверяет представимость всего `auth` ([DECISION §10.1](../../docs/architecture-v0.2/DECISION.md#101-erratum-e0a-auth-w2-s1-01-closed)). В теле SQ поле `preq` имеет тип `Option PageRequest`.

### Номера конструкторов

| Сумма | Номер и конструктор с аргументами |
|---|---|
| `Bool` | `0 false, 1 true` |
| `Option T` | `0 None, 1 Some(T)` |
| `Pat T` | `0 Any, 1 OneOf(list T)` |
| `AnchorStatus` | `0 verified, 1 candidate, 2 unavailable` |
| `Effect` | `0 Allow, 1 Deny` |
| `Op` | `0 citation, 1 translation, 2 derived_display, 3 external_model, 4 ocr, 5 acquisition, 6 storage, 7 index, 8 discovery, 9 remote_view, 10 export, 11 log, 12 debug, 13 cache, 14 offline, 15 redistribution` |
| `PageSt` | `0 NoClaim, 1 Verified(fac: dig, pages: list u64, anchors: set dig), 2 TextOnly(fac: dig)` |
| `TSt` | `0 Unreviewed` |
| `Kind` | `0 KQ, 1 KT(qref: u64), 2 KX(tag: u64)` |
| `Decision` | `0 DQ(QuoteOut), 1 DT(TransOut), 2 DW(Reason)` |
| `Unit` | `0 UnitOk(h: Header, items: list Item), 1 UnitW(Reason)` |
| `Reason` | `0 malformed_unit, 1 invalid_snapshot, 2 invalid_policy, 3 stale_policy, 4 invalid_context, 5 invalid_unit, 6 missing_entry, 7 evidence_revoked, 8 bad_span, 9 unverified_boundary, 10 context_mismatch, 11 permission_denied, 12 permission_unknown, 13 permission_revoked, 14 unverified_page, 15 unsupported_type, 16 missing_basis, 17 missing_payload, 18 missing_record, 19 ambiguous_payload, 20 ambiguous_record, 21 malformed_payload, 22 malformed_response, 23 bad_segmentation, 24 record_mismatch, 25 invalid_record` |

`KX` хранит тег элемента вместе с собственным номером конструктора, поэтому ограничение `g ∉ KnownTags` относится только к SX.

## Метки и адреса

```text
obj(m,v)    = enc_Bytes(ascii(m)) ‖ BE_8(n) ‖ enc(v)
digest(m,v) = d,  где BE_ℓ(d) = Hash(obj(m,v))
```

`m` — метка из первого столбца, `ascii(m)` — её байты, `v` — значение типа из второго. Запись `X∖f` обозначает тип `X` без первого поля `f`.

| Метка `m` | Тип `v` | Что даёт `digest` |
|---|---|---|
| `idris:e0:entry` | `Entry∖id` | `Entry.id` |
| `idris:e0:anchor` | `Anchor∖aid` | `Anchor.aid` |
| `idris:e0:manifest` | `Manifest` | `kid(M)` |
| `idris:e0:policy` | `Policy∖pid` | `Policy.pid` |
| `idris:e0:pep-record` | `Record∖rid` | `Record.rid` |
| `idris:e0:skeleton` | `Bytes` | `dsk` над байтами `u.sb` |
| `idris:e0:tpayload` | `list (u64 × Bytes)` | `dpay` над `u.pay` |
| `idris:e0:quote` | `QuoteOut` | дайджест цитаты |
| `idris:e0:translation` | `TransOut` | дайджест перевода |
| `idris:e0:unit` | `Unit` | дайджест единицы |
| `idris:e0:input-O` | `u64 × list Record` | `dO` над ⟨schema, O⟩ |
| `idris:e0:input-H` | `u64 × list Policy` | `dH` над ⟨schema, H⟩ |
| `idris:e0:input-Rv` | `u64 × Option Empty` | `dRv` над ⟨schema, None⟩ |
| `idris:e0:pep-source` | `dig × u64 × u64 × Text` | обязательство ⟨rev, aoff, len, src⟩ |

`Empty` — пустой тип, поэтому в E0a единственное значение `Option Empty` — `None`. `dsk` и `dpay` берутся над исходными байтами и определены также тогда, когда skeleton или payload не разбирается. Для `Entry`, `Anchor`, `Policy` и `Record` выполнено `enc(x) = BE_ℓ(f) ‖ enc(x∖f)`.

Заняты и не могут использоваться повторно ещё семь меток §15. Их типы задаются вне этой спецификации.

| Метка | Где задаётся тип |
|---|---|
| `idris:e0:pep-exec`, `idris:e0:input-X` | аттестация X, [§16.4](A1_SPECIFICATION_R5_CANDIDATE.md#16-обязательства-системы-вне-чистой-функции) |
| `idris:e0:request`, `idris:e0:signed-unit` | ReqAPI и SU, §16.2 |
| `idris:e0:ext-id` | внешний идентификатор провайдера, §16.1 (S4) |
| `idris:e0b:claim-t`, `idris:e0b:report` | E0b, §14 |

Новая метка и тип для занятой метки добавляются при том же `n`. Изменение существующей строки таблиц требует нового `n`.

## Законы кодека

`dec_T : Bytes → Option T` — разбор целой строки. Для `SItem`, каждого типа `T` реестра, включая суммы, и каждого типа `v` из таблицы меток требуется

```text
C1  ∀ v,        Enc(v) → dec_T(enc(v)) = Some v
C2  ∀ b v,      dec_T(b) = Some v → Enc(v) ∧ enc(v) = b
C3  ∀ v w r s,  Enc(v) ∧ Enc(w) ∧ enc(v) ‖ r = enc(w) ‖ s → v = w ∧ r = s
```

C1 и C2 задают `dec_T` однозначно. Если `dec` и `dec′` удовлетворяют обоим законам и `dec(b) = Some v`, то `Enc(v)`, `enc(v) = b` и `dec′(b) = Some v`. Поэтому отклоняются обрыв и лишние байты в конце, неизвестный номер конструктора, избыточная или неполная UTF-8, суррогат, повтор и перестановка в множестве. Если тело с тегом 0 или 1 не разбирается целиком, отклоняется весь skeleton, такой элемент не становится SX.

Из C3 следует, что `enc(v)` не бывает собственным префиксом `enc(w)`, а конкатенация кодировок для заданной последовательности типов инъективна.

```text
C4  ∀ m m′ v v′,  Enc(v) ∧ Enc(v′) ∧ obj(m,v) = obj(m′,v′) → m = m′ ∧ v = v′
C5  ∀ x y,        Enc(x) ∧ Enc(y) → (x < y ⇔ enc(x) <_lex enc(y))
```

C4 опирается только на попарное различие меток и на законы C1–C3 для типа каждой метки. Поэтому она сохраняется при добавлении в реестр новой метки с собственным типом. Объект с меткой `m` разбирается по тем же законам для `obj(m,·)`, чужая метка и другой номер схемы отклоняются. C5 относится к значениям одного типа среди `u64`, `dig` и пар из них, `<` — порядок §1.4.

Условие `2·ℓ + 18 < 2^64` обеспечивает, что длина тела SQ представима и `enc` определена на всех `SItem` и `Sk` из `Enc`. Без него разбор по длине кадра нарушает C1. Для остальных типов и для ENC условие не требуется.

## Кодируемость выхода

```text
EncParams(𝒫) :⇔  (∀ M,    𝒫.kid(M) < 2^(8·ℓ))
              ∧  (∀ b sk, 𝒫.dec_sk(b) = Some sk → Enc(sk))
              ∧  (∀ b tp, 𝒫.dec_tp(b) = Some tp → Enc(tp))
              ∧  (∀ b gs, 𝒫.parseT(b) = Some gs → Enc(gs))

ENC  ∀ 𝒫 M Π H O c t u,
       EncParams(𝒫) ∧ Enc(M) ∧ Enc(Π) ∧ Enc(H) ∧ Enc(O) ∧ Enc(c) ∧ t < 2^64 ∧ Enc(u)
       → Enc(gate_a(𝒫; ⟨M,Π,H,O,c,t⟩; u))
```

Дайджесты 𝒫 имеют ту же длину `ℓ`, `gs` имеет тип `list Seg`. Заключение относится ко всему `Unit`, в том числе к `UnitW`, заголовку, DW и порядку `anchors`. Условия WF, успех допуска и положительность `ℓ` в посылки не входят.

При `dec_sk := dec_Sk` и `dec_tp := dec_TP` второе и третье условия дают C2, при `kid(M) := digest(manifest,M)` первое следует из длины `Hash` для всех `M`, в том числе вне `Enc`. `parseT` разбирает внешний формат, и четвёртое условие для него обосновывается отдельно. Параметр вправе дополнительно отклонять входы сверх лимита размера. EncParams при этом сохраняется, а C1 относится к `dec_Sk` и `dec_TP`, а не к параметру с лимитом.

## Границы

- `Enc` не заменяет WF. Манифест с повтором `EvId` и разным содержимым кодируем, отказ даёт G2.
- Кодек не сравнивает поле `schema` внутри `M` и ⟨schema, ·⟩ с `n`, а адрес в первом поле — с содержимым. Это обязанности сборки, хранилища и signer (§16.1, §16.2).
- В модели `Hash` тотальна. SHA-256 определён для строк короче `2^61` байтов, а `Enc` допускает и более длинные объекты, поэтому реализация отклоняет их до вызова `Hash`.
- C4 говорит о байтах до `Hash`. Чтобы из равенства дайджестов заключить о равенстве значений, нужна FV-A2. Объекты разных схем не сопоставляются (§15).
- Из C1–C5 и ENC не следуют соответствие реализации на Rust, пределы памяти, диапазоны SQL и подлинность подписи.
