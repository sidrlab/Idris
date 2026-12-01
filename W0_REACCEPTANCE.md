# Idris W0 — контрольная приемка исправлений

**Вердикт W0 — PASS.** Оба замечания независимой экспертизы закрыты. Все семь целей соответствуют frozen A1-r4. W0 готов к полной семантической приемке и переходу к W1.

| Замечание | Решение | Основание |
|---|---|---|
| W0-S1-02 — `LG.2` | **CLOSED** | Достаточно произвольного отношения с иррефлексивностью и транзитивностью. Сигнатура и доказательство свободны от вычислимого компаратора. |
| W0-S1-01 — `Bytes` | **CLOSED** | Каждый `Byte` ограничен диапазоном 0–255. `Bytes` биективно соответствует спискам допустимых натуральных байтов с сохранением позиции и кратности. |

**Проверенный SHA** — `7550847ab4341efd8b2a69c15acb567bc766a079`. Предыдущий проверенный SHA — `62632d96a123dd61a439c3dbb10313505d5257cb`. Frozen A1-r4 — `8bb45d626aac07efe014a749483e55f020ecd716`, blob `f549e4266778ed9e96235ba97fa9ad2c38f915f8`. Blob совпал на обеих проверенных ревизиях и на базе PR `4d406087e378527330dc7446c7e0804b069daa4b`. База отличается от проверенного SHA только `W0_STATUS.md`. [Diff исправлений](https://github.com/sidrlab/Idris/compare/62632d96a123dd61a439c3dbb10313505d5257cb...7550847ab4341efd8b2a69c15acb567bc766a079), [предыдущая экспертиза PR №10](https://github.com/sidrlab/Idris/pull/10), [frozen A1-r4](https://github.com/sidrlab/Idris/blob/8bb45d626aac07efe014a749483e55f020ecd716/research/evidence-agent/A1_SPECIFICATION.md)

## Полнота чтения

Все семь измененных и добавленных `.v` прочитаны непосредственно из проверенного коммита, с первой до последней строки, включая доказательства, импорты и комментарии. Полностью прочитаны обе конфигурации сборки. Неизменные модули, проверенные в PR №10, сверены по Git-объектам. `GenericSpec.v`, `GenericAlg.v`, `OrderInstances.v` и `AuditGeneric.v` дополнительно перечитаны полностью. Для цепочки равенства сертификатов полностью прочитан `Eqdep_dec.v` из использованной Stdlib 9.0.0, строки 1–406. [Предыдущий реестр полного чтения](https://github.com/sidrlab/Idris/blob/c03aa6c8c5182aa1b6a9ed67556afc24ed72d1d9/W0_INDEPENDENT_REVIEW.md), [Stdlib `Eqdep_dec.v`](https://github.com/rocq-prover/stdlib/blob/fda356e01346f7766b282ef9f44080cce2be23b3/theories/Logic/Eqdep_dec.v)

| Файл | Изменение | Полностью прочитаны |
|---|---|---|
| `Types.v` | Изменен | 1–48 |
| `TextSpec.v` | Изменен | 1–19 |
| `ByteAlg.v` | Добавлен | 1–17 |
| `ByteRefl.v` | Добавлен | 1–85 |
| `GenericRefl.v` | Изменен | 1–145 |
| `RegressionW0.v` | Добавлен | 1–26 |
| `Audit.v` | Изменен | 1–22 |
| **Всего измененных `.v`** | **7 файлов** | **362 строки** |
| `_CoqProject` | Изменен | 1–19 |
| `.github/workflows/rocq-w0.yml` | Изменен | 1–45 |

## W0-S1-02 — LG.2

Проверена экспортированная сигнатура `@LG_2`:

```coq
forall (A : Type) (R : A -> A -> Prop),
  (forall x, ~ R x x) ->
  (forall x y z, R x y -> R y z -> R x z) ->
  forall (l m : list A) (P : A -> Prop),
    CanonSet R l P -> CanonSet R m P -> l = m.
```

Иррефлексивность и транзитивность входят в любой строгий линейный порядок. Отсутствие требования трёхчленности расширяет область утверждения, сохраняя оба `CanonSet` одного `P` и равенство списков. По-прежнему не требуется разрешимость `P`. В `GenericRefl.v:4–72` переход от соседних сравнений к сравнению со всем хвостом использует транзитивность. Две различные головы при одинаковом членстве дали бы `R x y` и `R y x`, что противоречит иррефлексивности. После установления общей головы иррефлексивность исключает ее из обоих хвостов, и индукция завершается по списку. Разбиения по членству получены из посылок. Исключенное третье и вычислимый порядок в этом доказательстве не нужны. [Реляционное доказательство](https://github.com/sidrlab/Idris/blob/7550847ab4341efd8b2a69c15acb567bc766a079/verification/evidence-agent/rocq/GenericRefl.v#L4-L72), [frozen LG.1/LG.2](https://github.com/sidrlab/Idris/blob/8bb45d626aac07efe014a749483e55f020ecd716/research/evidence-agent/A1_SPECIFICATION.md#L857-L858)

`LG_1` сохранила прежнюю сигнатуру с `StrictOrder`, необходимым для вычисления `sort_uniq`. `GenericAlg` и `GenericSpec` побайтно совпадают с прежней ревизией. Реляционные вспомогательные леммы теперь принимают отношение напрямую. В алгоритмических леммах оно инстанциируется как `order_lt O`. Модульный импорт `GenericAlg` нужен секции с `LG_1`. Цепочка `LG_2` его вычисления не использует. `StrictlySorted_index` сохранена. Прямые проверки обеих экспортированных сигнатур, аудит восьми вспомогательных лемм и сортировка лексикографических пар с повтором прошли. `RegressionW0.LG2_without_comparator` независимо от инстанций порядка компилируется с одними `R`, иррефлексивностью и транзитивностью. Текущие клиенты обобщенных лемм учтены по поиску употреблений и полной сборке. [Алгоритмические леммы и позиционная форма](https://github.com/sidrlab/Idris/blob/7550847ab4341efd8b2a69c15acb567bc766a079/verification/evidence-agent/rocq/GenericRefl.v#L74-L145)

## W0-S1-01 — Byte и Bytes

`Byte` хранит `n : nat` с сертификатом `(n <? 256) = true`. `Nat.ltb_lt` превращает сертификат в `n < 256` для любого значения `Byte`. Прежний свидетель `[256] : Bytes` не типизируется. Отдельно проверены отказ конструктора `mkByte 256 eq_refl` и утверждение `∀ b : Byte, byte_nat b ≠ 256`, которое исключает недопустимое значение независимо от способа построения сертификата. [Носитель](https://github.com/sidrlab/Idris/blob/7550847ab4341efd8b2a69c15acb567bc766a079/verification/evidence-agent/rocq/Types.v#L22-L28), [frozen §2](https://github.com/sidrlab/Idris/blob/8bb45d626aac07efe014a749483e55f020ecd716/research/evidence-agent/A1_SPECIFICATION.md#L100-L117)

| Свойство | Проверка |
|---|---|
| Корректность и полнота для одного байта | `byte_of_nat_sound` восстанавливает исходное число из любого `Some b`. `byte_of_nat_exists` дает успех ровно при `n < 256`. Обе ветви `bool_dec` соответствуют одной проверке, без усечения. |
| Равенство сертификатов | В `byte_of_nat_roundtrip` сертификаты `E` и `H` имеют один тип равенства двух значений `bool`. `UIP_dec` получает разрешимое равенство `bool` через `decide equality` и дает `E = H`. После подстановки совпадает вся запись `mkByte n H`. Отрицательная ветвь противоречит исходному `H`. Проверен пример с непрозрачным сертификатом для 255 и сертификатом `eq_refl`. |
| Корректность и полнота для списка | `bytes_to_nats_valid` дает `Forall (λ n. n < 256)`. `bytes_of_nats_exists` доказывает обратную достижимость ровно для списков с этим свойством. Локальный `None` делает весь результат `None`. |
| Обратимость и инъективность | `bytes_representation` устанавливает `bytes_of_nats ns = Some bs ↔ bytes_to_nats bs = ns`. `bytes_of_nats_roundtrip` возвращает исходное `bs` с точным равенством. При совпадении проекций применение одного и того же обратного преобразования дает равенство исходных списков через инъективность `Some`. |
| Порядок и кратность | Проекция — `map byte_nat`. Проверены сохранение длины и формула `nth_error (bytes_to_nats bs) i = option_map byte_nat (nth_error bs i)`. Сборка списка в `bytes_of_nats` добавляет ровно одну голову к преобразованному хвосту. Успех возвращает полное исходное значение по позициям, включая повторения. |

Цепочка `UIP_dec` в Stdlib строится из разрешимого равенства через `eq_dep_eq_dec`. `Print Assumptions UIP_dec` и все десять запросов к леммам `ByteRefl` вернули закрытый глобальный контекст. Здесь свойство доказано для равенства на конкретном разрешимом типе. Глобальные аксиомы иррелевантности доказательств, UIP или функциональной экстенсиональности не привлекаются. [Преобразования](https://github.com/sidrlab/Idris/blob/7550847ab4341efd8b2a69c15acb567bc766a079/verification/evidence-agent/rocq/ByteAlg.v), [доказательства](https://github.com/sidrlab/Idris/blob/7550847ab4341efd8b2a69c15acb567bc766a079/verification/evidence-agent/rocq/ByteRefl.v)

Носитель пригоден для дальнейших W1–W8. Он дает конечные значения байта, а `Bytes` хранит произвольные конечные последовательности таких значений. Разрешимое равенство для `Byte` и `Bytes` построено во временной проверке через равенство проекций и инъективность. RawUnit, тело `SX` и `Record.resp` могут хранить его без потери содержимого. Предикаты могут использовать `Types` и `TextSpec` без импорта `ByteAlg`. Ограничение длины в `bounded`, каноническое кодирование §15 и свойства `dec_sk`/`dec_tp`/`parseT` остаются отдельными обязательствами. Биекция с допустимыми списками чисел этих свойств не утверждает. [RawUnit и SX](https://github.com/sidrlab/Idris/blob/8bb45d626aac07efe014a749483e55f020ecd716/research/evidence-agent/A1_SPECIFICATION.md#L379-L396), [Record PEP](https://github.com/sidrlab/Idris/blob/8bb45d626aac07efe014a749483e55f020ecd716/research/evidence-agent/A1_SPECIFICATION.md#L410-L420), [кодируемость](https://github.com/sidrlab/Idris/blob/8bb45d626aac07efe014a749483e55f020ecd716/research/evidence-agent/A1_SPECIFICATION.md#L1068-L1082)

## Машинные проверки и регрессии

- Скопированы 18 исходников и `_CoqProject` из контрольного SHA. Хеш каждой копии сверялся с Git-объектом. `rocq dep` подтвердил граф зависимостей и соответствие списка сборки. Регулярное выражение штатного CI для запрещенных деклараций проверено по всему проектному набору.
- Локально использованы Rocq 9.1.1, Stdlib 9.0.0 (`fda356e01346f7766b282ef9f44080cce2be23b3`) и OCaml 5.4.1. Все 18 модулей скомпилированы. `rocq check` успешно перепроверил `Idris.Audit`, `Idris.AuditGeneric`, `Idris.AuditText` и `W0Review.IndependentExamples` вместе с их зависимостями.
- Получено 32 штатных строки `Closed under the global context` — 6 в `AuditGeneric`, 3 в `AuditText`, 3 в `ManifestRefl`, 20 в `Audit`. Все семь целей (`LG_1`, `LG_2`, `L2_2`, `L3_1`, `L3_2`, `L3_4`, `L3_5`) названы в итоговом аудите. Формулировки и смысл `L2_2` и четырех целей `L3.*` сохраняются по неизменным определениям и доказательствам. В `TextSpec` изменилась только проверка списка сырых байтов. Дополнительный временный аудит дал 22 закрытых вывода для всех десяти байтовых лемм и теорем, `UIP_dec`, восьми общих вспомогательных лемм, двух разрешителей равенства и примера равенства сертификатов.
- Штатные `ExamplesW0` и `RegressionW0` скомпилированы. В `RegressionW0` шесть `Example` и две ожидаемые ошибки типизации. Дополнительно проверены прямой и обратный проход по последовательности всех 256 допустимых значений, отказ при 256 в начале, в середине и в конце, отказ при 257, равенство разных сертификатов и позиционная формула проекции. Все 22 прежних независимых примера и вспомогательная положительная лемма сохранены побайтно, скомпилированы и проверены ядром. Адаптация интерфейсов им не потребовалась. [Модуль независимых примеров](research/reviews/w0/IndependentExamples.v)
- Run `46566964030` завершился успешно на точном SHA `7550847`. В журнале подтверждены Rocq 9.1.1, Stdlib 9.0.0, OCaml 4.14.2 и успешный `rocq check`. Локальный прогон выполнен вне CI-контейнера. [Штатный CI](https://github.com/sidrlab/Idris/actions/runs/46566964030)

Новых семантических дефектов при сверке измененных определений, доказательств и их областей применения не выявлено. Два файла PR — это заключение и модуль независимых тестов. Доказательства W0, frozen A1-r4 и штатная конфигурация сборки остались без изменений. Merge не выполнялся, W1 не начат.

## Воспроизведение независимых примеров

Из рабочей копии ветки рецензии в Bash с Rocq 9.1.1 и Stdlib 9.0.0. Если Stdlib собрана отдельно, в `review_stdlib` передается путь к ее каталогу `theories`.

```bash
set -euo pipefail
review_sha=7550847ab4341efd8b2a69c15acb567bc766a079
review_dir=$(mktemp -d)
review_stdlib_args=()
if [[ -n ${review_stdlib:-} ]]; then
  review_stdlib_args=(-R "$review_stdlib" Stdlib)
fi
mkdir "$review_dir/core" "$review_dir/review"
git archive "$review_sha" verification/evidence-agent/rocq |
  tar -x -C "$review_dir/core" --strip-components=3
cp research/reviews/w0/IndependentExamples.v "$review_dir/review/"
cd "$review_dir/core"
rocq dep "${review_stdlib_args[@]}" -f _CoqProject
while IFS= read -r source; do
  rocq compile -q "${review_stdlib_args[@]}" -Q . Idris "$source"
done < <(tail -n +2 _CoqProject)
cd "$review_dir/review"
rocq compile -q "${review_stdlib_args[@]}" -Q ../core Idris -Q . W0Review IndependentExamples.v
rocq check "${review_stdlib_args[@]}" -Q ../core Idris -Q . W0Review \
  Idris.Audit Idris.AuditGeneric Idris.AuditText W0Review.IndependentExamples
```
