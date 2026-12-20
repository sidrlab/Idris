# T4r. Первый отказ в E0a

Проект теоремы к [A1-r5 §9.2](A1_SPECIFICATION_R5_CANDIDATE.md#9-выход-gate) и [§10](A1_SPECIFICATION_R5_CANDIDATE.md#10-функция-допуска-gate_a). При нескольких нарушениях код отказа должен точно соответствовать **первому** нарушению в порядке §10. Проверяем код в момент выпуска. Границу между [полнотой допуска T4c](../../verification/evidence-agent/rocq/W10_STATUS.md#задание) и точностью кода задаёт [DECISION §49](../../docs/architecture-v0.2/DECISION.md#49-2026-12-19--нормативные-уточнения-пояснений-a1-r5). Подмены кода при сохранении допуска разобраны в [F-002](a1-r5-review/counterexamples/F-002/CHECK.md#контроль-на-фиксированных-входах).

Для механизации предлагается **W13**. W9–W12 уже имеют свои задачи, а [самопроверка комплекта](../../verification/evidence-agent/tools/test-check-package.sh) использует 13 для T4r в синтетической истории. Номер выбирает владелец по [DECISION §50](../../docs/architecture-v0.2/DECISION.md#50-2026-12-19--приоритет-математической-модели-e0).

## Формула и область наблюдения

В одной схеме возьмём произвольные параметры `p`, окружение `e = (M, Π, H, O, c, t)` и сырой вход `u`. Для произвольного кандидата `V` на выход определим условие `R(p,e,u,V)`. Цель **T4r** имеет вид

```text
∀ p e u, R(p,e,u, gate_a(p,e,u)).
```

Пусть `G(sk) ≡ p.dec_sk(u.sb) = Some sk ∧ AdmUnit(p,M,Π,c,t,sk)`, `S = sk.items`. Условие `R` состоит из двух частей.

1. На любом входе для каждого `ω ∈ Reason` требуется `V = UnitW ω ↔ First(G,ω)`.
2. При успехе общих проверок требуется **одна** пара `h,I` для всех позиций и кодов. Здесь `sᵢ = S[i]`, `dᵢ = I[i].d`, индексы с нуля.

```text
∀ sk, G(sk) → ∃ h I,
  V = UnitOk ⟨h,I⟩
  ∧ h = ⟨sk.uid, p.kid(M), Π.pid, c, t⟩
  ∧ map (λ x. (x.pid,x.κ)) I = map (λ s. (pid s,kind s)) S
  ∧ ∀ i < length S, ∀ ω ∈ Reason,
      (sᵢ = SQ … → (dᵢ = DW ω ↔ First(QS(sᵢ),ω)))
    ∧ (sᵢ = ST … → (dᵢ = DW ω ↔ First(TS(sᵢ,i,I),ω)))
    ∧ (sᵢ = SX … → (dᵢ = DW ω ↔ First(SX,ω)))
```

Равенство списков пар обеспечивает существование `I[i]` и сохраняет порядок, ссылки KT и теги KX. При `S = []` требуется `UnitOk ⟨h,[]⟩`. При провале G поэлементных наблюдений нет. Отказ на одной позиции не прерывает проверку остальных. Область `ω` во всех четырёх эквивалентностях — весь [Reason E0a](../../verification/evidence-agent/rocq/W2Types.v), включая коды других уровней. Причины рецензирования из E0b сюда не входят.

## Префикс и первый сбой

Для каждой цепочки `C` пронумеруем строки её таблицы с нуля в порядке сверху вниз. Пусть `n` — число строк. Свидетель `w` хранит данные успешно пройденных строк. В столбце Pass стрелка `↦` добавляет к `w` указанные значения, без стрелки `w′ = w`. Условие Fail связывает нарушение с равенством `ω` указанному коду. Других вариантов Fail нет.

```text
Prefix(C,0,w)      ↔ w = ⟨⟩
Prefix(C,k+1,w′)   ↔ ∃ w, Prefix(C,k,w) ∧ Pass(C,k,w,w′)       (k < n)
First(C,ω)         ↔ ∃ k < n, ∃ w, Prefix(C,k,w) ∧ Fail(C,k,w,ω)
Success(C)         ↔ ∃ w, Prefix(C,n,w)
```

Аргументы `p,e,u` опущены. Единственное обращение к данным ответа в условиях проверок — отношение AT1 в TS1 на более ранних позициях того же `I`. Остальные данные берутся из входов и префикса. Решение на проверяемой позиции, причина из ответа и успех будущего шага в Pass и Fail не входят.

Как в [§11](A1_SPECIFICATION_R5_CANDIDATE.md#11-независимый-предикат-допустимости), используем параметры, проекции, операции над числами и списками и декларативные предикаты. Условия не вызывают `gate_a`, `admitQ`, `admitT`, `lookup`, `bstat`, `eval`, `cover`, `part` или булевы проверки WF. Для определений исключены и транзитивные зависимости от `GateA`, `*Alg`, `*Refl`. В доказательстве можно использовать [T4c_unit и T4c_basis](../../verification/evidence-agent/rocq/GateAComplete.v) для выравнивания и связи AT1 с поиском основы соответственно.

## G. Отказ всей единицы

| Шаг | Pass | Fail и код UnitW |
|---|---|---|
| G1 | `p.dec_sk(u.sb) = Some sk ↦ sk` | `p.dec_sk(u.sb) = None` → `malformed_unit` |
| G2 | `WF_K(M)` | `¬WF_K(M)` → `invalid_snapshot` |
| G3 | `WF_Π(Π)` | `¬WF_Π(Π)` → `invalid_policy` |
| G4 | `Fresh(Π,t)` | `¬Fresh(Π,t)` → `stale_policy` |
| G5 | `WF_c(c)` | `¬WF_c(c)` → `invalid_context` |
| G6 | `WF_unit(sk)` | `¬WF_unit(sk)` → `invalid_unit` |

Полный префикс с данными `sk` равносилен `G(sk)`. G7–G9 формируют решения и единицу без новых причин UnitW. В G3 и TS5 ниже `WF_Π` включает представимость всего `auth`, в том числе `OneOf` и `revoked` по [DECISION §10.1](../../docs/architecture-v0.2/DECISION.md#101-erratum-e0a-auth-w2-s1-01-closed).

## Разрешения для QS5 и TS8

Для каждого запроса `rq = ⟨c.subj,rv,op,c.ter,c.pur,prv,t⟩` к текущей Π используем [EvalResult §5.3a](../../verification/evidence-agent/rocq/PolicySpec.v). Обозначим через `Oᵣ` отзыв объекта `RevO(Π,rv,t)`, через `D,A,B` соответственно существование `LiveDeny`, `LiveAllow`, `RevokedAllow` для этого запроса. Последнее означает активное подходящее Allow с отозванным основанием.

| Условие | Результат проверки права |
|---|---|
| `Oᵣ ∨ (¬Oᵣ ∧ ¬D ∧ ¬A ∧ B)` | Fail → `permission_revoked` |
| `¬Oᵣ ∧ D` | Fail → `permission_denied` |
| `¬Oᵣ ∧ ¬D ∧ A` | Pass без изменения данных |
| `¬Oᵣ ∧ ¬D ∧ ¬A ∧ ¬B` | Fail → `permission_unknown` |

Строки этой таблицы — альтернативы **одного** подшага. Отзыв объекта имеет приоритет перед Deny. При отсутствии обоих запретов живое Allow достаточно даже при другом отозванном основании.

## QS. Цитата

Для `SQ⟨pid,ev,off,len,preq⟩` положим `Entry(x,v) ≡ x ∈ M.E ∧ x.id = v`. При G единственность записи с данным идентификатором следует из K1. Для диапазона с концами `L = {off,off+len}` определим два условия по [§4.2](../../verification/evidence-agent/rocq/BoundarySpec.v).

```text
b(a) = p.gbw(win(x),sot(x),eot(x),length(x.cl)+a)
N    ≡ ∃ a ∈ L, b(a) = Some false
U₀   ≡ ∃ a ∈ L, b(a) = None ∧ x.base+a ∉ x.att
```

Для заявки на факсимиле `f` обозначим через `P(f)` конъюнкцию [Covered и PgCoh](../../verification/evidence-agent/rocq/PageSpec.v) с одними аргументами `(M,Π,t,x.rev,f,x.base+off,len)`.

| Шаг | Pass | Fail и код DW |
|---|---|---|
| QS1a | `Entry(x,ev) ↦ x` | `¬∃ x, Entry(x,ev)` → `missing_entry` |
| QS1b | `¬RevE(Π,ev,t)` | `RevE(Π,ev,t)` → `evidence_revoked` |
| QS2 | `1 ≤ len ∧ off+len ≤ length(x.txt)` | `len = 0 ∨ off+len > length(x.txt)` → `bad_span` |
| QS3a | `¬N` | `N` → `bad_span` |
| QS3b | `¬U₀` | `U₀` → `unverified_boundary` |
| QS4 | `c.sel = None ∨ c.sel = Some x.rev` | `∃ rv, c.sel = Some rv ∧ rv ≠ x.rev` → `context_mismatch` |
| QS5 | Pass права `(x.rev,citation,None)` | Fail того же права с его кодом |
| QS6 | `preq = None ∨ ∃ f fb, preq = Some⟨f,fb⟩ ∧ (P(f) ∨ fb = true)` | `∃ f, preq = Some⟨f,false⟩ ∧ ¬P(f)` → `unverified_page` |

QS3a проверяет оба конца до перехода к QS3b. При No и Unk в любом порядке первым будет `bad_span`. Прохождение обеих строк равносильно двум BoundaryOK. При конфликте страниц QS6 допускает TextOnly, если разрешён fallback, по [DECISION §10.2](../../docs/architecture-v0.2/DECISION.md#102-erratum-e0a-page-locality-w2-s2-02-closed). QS7 формирует DQ.

## TS. Перевод

Для `ST⟨pid,qref⟩` определим условия на данных префикса. Счётчики учитывают каждое вхождение, включая точные копии строк.

```text
Basis(j,q) ≡ j < i ∧ I[j] = ⟨qref,KQ,DQ q⟩
m          = count(u.pay, λ (pd,b). pd = pid)
l(tp)      = count(O, λ r. r.rid = tp.proc)
Bind       ≡ RecBind(r,c,q,t) ∧ r.tlang = tp.tlang
SegOK      ≡ Partition(gs,q.len) ∧ ∃ x, Entry(x,q.ev) ∧
               ∀ g ∈ gs, BoundaryOK(x,q.off+g.off) ∧ g.tgt ≠ ⟨⟩
                        ∧ valid(g.tgt) ∧ ¬bidi_ctrl(g.tgt)
```

| Шаг | Pass | Fail и код DW |
|---|---|---|
| TS1 | `Basis(j,q) ↦ (j,q)` | `¬∃ j q, Basis(j,q)` → `missing_basis` |
| TS2 | `m = 1 ∧ (pid,b) ∈ u.pay ↦ b` | `m = 0` → `missing_payload`, `m ≥ 2` → `ambiguous_payload` |
| TS3 | `p.dec_tp(b) = Some tp ↦ tp` | `p.dec_tp(b) = None` → `malformed_payload` |
| TS4 | `l(tp) = 1 ∧ r ∈ O ∧ r.rid = tp.proc ↦ r` | `l(tp) = 0` → `missing_record`, `l(tp) ≥ 2` → `ambiguous_record` |
| TS5a | `Bind` | `¬Bind` → `record_mismatch` |
| TS5b | `RecPol(H,r)` | `¬RecPol(H,r)` → `invalid_record` |
| TS6 | `p.parseT(r.resp) = Some gs ↦ gs` | `p.parseT(r.resp) = None` → `malformed_response` |
| TS7 | `SegOK` | `¬SegOK` → `bad_segmentation` |
| TS8a | Pass права `(q.rev,translation,None)` | Fail того же права с его кодом |
| TS8b | Pass права `(q.rev,derived_display,Some r.prov)` | Fail того же права с его кодом |

G6 гарантирует более раннюю SQ с нужным pid. Она могла получить DW, поэтому TS1 требует именно DQ. Для данного `I` единственность основы следует из выравнивания и `WF_unit`. Наличие записи `Entry(x,q.ev)` для выпущенной Q следует из T4 и AQ1. Это следствие не требуется как входная гипотеза TS7.

В TS5b [RecPol](../../verification/evidence-agent/rocq/PepSpec.v) требует ровно одну политику из H с `pid = r.ppid`, её `WF_Π`, свежесть и разрешение `external_model` для провайдера `Some r.prov` в момент `r.top`. Любое нарушение здесь даёт `invalid_record` после успешной TS5a. TS8b достижим только при Allow в TS8a. TS9 формирует DT.

## SX. Неизвестный вид

Для каждой `SX⟨pid,tag,body⟩` цепочка состоит из одной строки с пустым префиксом. Pass всегда ложен, Fail равносилен `ω = unsupported_type`. Поэтому требуется `dᵢ = DW ω ↔ ω = unsupported_type` независимо от тела и решений соседей.

## Проверяемые следствия порядка

Для каждой применимой цепочки при `Prefix(C,k,w)` и `k < n` требуется ровно одна возможность — Pass с однозначными следующими данными либо Fail с единственным кодом. Единственность данных не требует единственности разрешающего правила. Для всей цепочки должен выполняться ровно один из двух случаев — `Success(C)` или `∃! ω, First(C,ω)`. При полном успехе `First(C,ω)` ложно для всех ω. При отказе код может совпадать у разных подшагов, поэтому по одному коду нельзя восстановить внутреннюю трассу.

Контрольные следствия для [конфликтов F-002 и TS8](VERIFICATION_PROGRAM.md#t4r-и-первый-отказ) при успешном префиксе до указанного шага приведены ниже.

| Условия | Первый отказ | Исключённая подмена |
|---|---|---|
| G2 и G3 нарушены | G2 → `invalid_snapshot` | `invalid_policy` |
| QS2, нулевая длина и Unknown для citation | QS2 → `bad_span` | `permission_unknown` |
| TS2, при допущенной основе нет строки payload | TS2 → `missing_payload` | `malformed_payload`, для TS3 нет байтов |
| TS8, Unknown для translation и Deny(rule) для derived_display | TS8a → `permission_unknown` | `permission_denied` |
| SX при любом отказе соседнего ST | SX → `unsupported_type` | Любой другой код |
