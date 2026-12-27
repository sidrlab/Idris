# W9 — рецензированный перевод E0b и совокупный аудит E0

[Задание](../../rocq/W9_STATUS.md#совокупный-аудит) требует сопоставить обе спецификации E0 и все принятые расширения с именами Rocq, посылками и внешними предпосылками. Нормативы — [A1-r5](../../../../research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md) на теге `e0a-a1-r5-frozen` и [E0B.md](../../../../research/evidence-agent/E0B.md) на теге `e0b-frozen`, для E0b — ещё и [правило старшинства](../../../../research/evidence-agent/E0B.md#соответствие-a1-r5) над местами A1-r5 вне §14.

**Посылки** — то, что стоит в самой теореме. Слово «нет» означает, что теорема верна для любых аргументов. Условие вида «`gate_b` выпустил единицу» ограничивает случай, о котором идёт речь, и к предположениям о мире не относится.

**Сверка.** Имена Rocq записаны как `Модуль.имя` и стоят между пометками `rocq-names`. [AuditE0.v](../../rocq/AuditE0.v) печатает посылки каждого из них. [audit.py](audit.py) сверяет таблицы с репозиторием и со сборкой, его запускает [сценарий этапа](reproduce.sh). Он проверяет, что

- в таблицах и в `AuditE0` одни и те же 433 имени, и каждое даёт `Closed under the global context`;
- в разделе 1 названы ровно 113 теорем, которые стоят в таблицах целей принятых аудитов W8, W10, W13 и W11, и для каждой указан этап, на котором появился её модуль;
- в разделе 2 названы все 197 определений семи модулей спецификации E0b по спискам объявлений компилятора, а тип каждой из 34 теорем [раздела 2.3](#23-утверждения-о-выходе-gate_b) говорит о `GateB.gate_b`;
- столбец «Опирается на» совпадает с выводом `Print Opaque Dependencies`;
- SHA этапов совпадают с тегами и решениями о приёмке, а принятые исходники, сценарии и журналы — с тегами. В журналах W10, W13 и W11 стоит `LOCAL PASS` на принятом SHA;
- материалы рецензий и `research/evidence-agent` не изменились с базы W9, обе спецификации совпадают со своими тегами.

После приёмки W9 то же проверяется и для неё самой.

Сценарий, кроме того, печатает посылки всех 855 объявлений W9, сверяет с [STATEMENTS.txt](STATEMENTS.txt) определения спецификации и типы всех утверждений W9, названных здесь, и сверяет [таблицу мутантов](#45-мутанты) с их файлами.

Смысл формулировок и посылок машина не сверяет, это предмет рецензии.

## 1. E0a

### 1.1. Принятые этапы

Приёмка E0a — W0–W8 в границе [A1-r5 §18](../w8/AUDIT.md#110-граница-приёмки-e0a-a1-r5-18). W10, W13 и W11 добавили полноту, точную причину отказа и кодирование.

| Этап | Принятый SHA | Решение | Аудит |
|---|---|---|---|
| W0 | `7550847ab4341efd8b2a69c15acb567bc766a079` | [§8](../../../../docs/architecture-v0.2/DECISION.md#8-приемка-w0-и-переход-к-w1) | [W8, 1.1](../w8/AUDIT.md#11-w0-a1-r5-13) |
| W1 | `728d45831f35dae51e6232565ab7f8a16fd1baa3` | [§9](../../../../docs/architecture-v0.2/DECISION.md#9-freeze-a1-r5-e0a-приемка-w1-и-разрешение-w2) | [W8, 1.2](../w8/AUDIT.md#12-w1-a1-r5-35) |
| W2 | `5d7f13cd73c1db1ba99dd4f59d2b6066358fd704` | [§10](../../../../docs/architecture-v0.2/DECISION.md#10-приёмка-w2-нормативные-errata-a1-r5-и-разрешение-w3) | [W8, 1.3](../w8/AUDIT.md#13-w2-a1-r5-35-510) |
| W3 | `7872a909ecc2bc48386e81fa8ad9e794e0c9c472` | [§11](../../../../docs/architecture-v0.2/DECISION.md#11-приёмка-a2w3-2026-12-02) | [W8, 1.4](../w8/AUDIT.md#14-w3-a1-r5-11-132) |
| W4 | `0652fdb6a5b1f6a56be6b77f13688a81a0237d61` | [§15](../../../../docs/architecture-v0.2/DECISION.md#15-2026-12-04--w4-принят) | [W8, 1.5](../w8/AUDIT.md#15-w4-a1-r5-131) |
| W5 | `798199e37966dcab75013a296ed066f0f2599f58` | [§17](../../../../docs/architecture-v0.2/DECISION.md#17-2026-12-05--w5-принят) | [W8, 1.6](../w8/AUDIT.md#16-w5-a1-r5-9-122-133) |
| W6 | `cd3cf1f6b5bf9052c0952a4128ab459e6ebf6655` | [§19](../../../../docs/architecture-v0.2/DECISION.md#19-2026-12-05--w6-принят) | [W8, 1.7](../w8/AUDIT.md#17-w6-a1-r5-121-134-136) |
| W7 | `2b549c32d711cdad83f9b09984fb609d51863401` | [§22](../../../../docs/architecture-v0.2/DECISION.md#22-2026-12-05--w7-принят) | [W8, 1.8](../w8/AUDIT.md#18-w7-a1-r5-135) |
| W8 | `34f4b7dce0afd70b010084e6d8554bf779b226ad` | [§24](../../../../docs/architecture-v0.2/DECISION.md#24-2026-12-06--w8-принят) | [W8](../w8/AUDIT.md) |
| W10 | `75e9b268ef3c64e85f0b79964bd5cd0bfd21785b` | [§53](../../../../docs/architecture-v0.2/DECISION.md#53-2026-12-20--w10-принят) | [W10](../w10/AUDIT.md) |
| W13 | `a4e955085ec2432b1278e67ee8618a8813c93f1a` | [§57](../../../../docs/architecture-v0.2/DECISION.md#57-2026-12-23--w13-принят) | [W13](../w13/AUDIT.md) |
| W11 | `96e73178828b7748bac425b7e263e31d5d25f9e5` | [§61](../../../../docs/architecture-v0.2/DECISION.md#61-2026-12-24--w11-принят) | [W11](../w11/AUDIT.md) |

### 1.2. Цели

Таблица — указатель. Формула, инвариант, случаи и мутанты каждой цели — в строке принятого аудита, определения E0a — в [разделе 1.11 аудита W8](../w8/AUDIT.md#111-определения-на-которые-опираются-формулировки-целей) и в [аудите W11](../w11/AUDIT.md#формат-строки-codecmd-и-определения).

<!-- rocq-names: accepted -->

| Цель | Имя в Rocq | Посылки | Этап |
|---|---|---|---|
| LG.1, LG.2 | `GenericRefl.LG_1`, `GenericRefl.LG_2` | LG.1 — нет. LG.2 — `R` иррефлексивно и транзитивно | W0 |
| L2.2 | `TextRefl.L2_2` | `off + len ≤ \|x\|` | W0 |
| L3.1, L3.2 | `ManifestRefl.L3_1`, `ManifestRefl.L3_2` | `WF_K`, обе записи из манифеста. L3.1 — равные `eid`. L3.2 — равные `erev`, срез внутри каждой записи | W0 |
| L3.4, L3.5 | `ManifestRefl.L3_4`, `ManifestRefl.L3_5` | L3.4 — `\|cl\| ≤ base`. L3.5 — нет | W0 |
| L3.8 | `BoundaryRefl.L3_8` | `WF_K`, две записи одной ревизии, `i` внутри обеих, BoundaryOK в одной из них | W1 |
| L4.1 и отражения §4.3 | `BoundaryRefl.L4_1`, `BoundaryRefl.has_Bb_ref`, `BoundaryRefl.inline_safeb_ref`, `BoundaryRefl.bidi_ctrlb_ref` | Нет | W1 |
| L5.1, L5.3, L5.4, L5.6 | `PolicyRefl.L5_1`, `PolicyRefl.L5_3`, `PolicyRefl.L5_4`, `PolicyRefl.L5_6` | Нет | W1 |
| L5.2, L5.7 | `PolicyRefl.L5_2`, `PolicyRefl.L5_7` | L5.2 — `Fresh`, `t ≤ u < lease`. L5.7 — список `as` состоит ровно из нужных Anchor | W1 |
| L5.8, четыре исхода | `PolicyRefl.eval_result_ref`, `PolicyRefl.eval_allow_ref`, `PolicyRefl.eval_rule_denied_ref`, `PolicyRefl.eval_revoked_ref`, `PolicyRefl.eval_unknown_ref` | Нет | W1 |
| L3.3 | `PageRefl.L3_3` | `PgCoh`, оба списка страниц по `PagesRel` | W2 |
| L6.1, L7.1, L8.1 | `InputRefl.L6_1`, `InputRefl.L7_1`, `PepRefl.L8_1_bind`, `PepRefl.L8_1_match`, `PepRefl.L8_1_pol` | Нет | W2 |
| L10.1, L10.2, L10.4 | `SegRefl.L10_1`, `PageRefl.L10_2_some`, `PageRefl.L10_2_none`, `InputRefl.L10_4_payload`, `InputRefl.L10_4_record` | Нет | W2 |
| L10.3 | `LookupRefl.L10_3` | `K1` | W2 |
| Тотальность `gate_a` | `GateARefl.gate_a_total` | Нет | W2 |
| L11.2 | `AdmissibleAUnique.L11_2_Q`, `AdmissibleAUnique.L11_2_T` | Два допуска одного элемента. Для T ещё `NoDup` по `pid` | W3 |
| T4 | `GateASound.T4` | Нет | W3 |
| N-U, N-Q, N-X, N-T | `GateANegative.N_U`, `GateANegative.N_Q`, `GateANegative.N_X`, `GateANegative.N_T` | Единица, цитата или перевод недопустимы. Для N-X — элемент SX в выпуске | W3 |
| T1′ (a)–(g) | `TheoremsA.T1'`, `TheoremsW6.T1'_full`, `TheoremsW6.f_interval` | `gate_a` выпустил единицу с DQ на месте `i`. Интервал в (f) — `t ≤ t′ < q.vu` | W4, W6 |
| T1′ (h), (h′) | `TheoremsA.T1'_h`, `TheoremsA.T1'_h'` | Две выпущенные цитаты с равными `rev`, `aoff`, `len`. (h) — один манифест, для страниц ещё общие Π и `t`. (h′) — K4 на объединении | W4 |
| T5 | `TheoremsT5.T5`, `TheoremsW6.T5_b_full_gate`, `TheoremsW6.T5_full` | `gate_a` выпустил единицу | W5, W6 |
| Лемма 13.4.1, T7, T7-view | `TheoremsT7.L13_4_1`, `TheoremsT7.T7`, `TheoremsT7.T7_view` | T7 — равные разборы skeleton. Лемма — единица выпущена, на месте `i` стоит SQ | W6 |
| STAB_a | `StabA.STAB_a`, `StabA.STAB_a_Q`, `StabA.STAB_a_T` | DQ или DT со сроком `vu`, `t ≤ t′ < vu`. Для частей Q и T ещё `Fresh` | W6 |
| NV_a (i)–(iv) | `NonVacuityA.NV_a_i_holds`, `NonVacuityA.NV_a_ii_holds`, `NonVacuityA.NV_a_iii_holds`, `NonVacuityA.NV_a_iv_holds` | `ℓ ≥ 1`, `N_max ≥ 2`, NV-GB, NV-DEC. Для (iii) ещё NV-FR | W7 |
| NV_sat, NV_a при 𝒫₀ | `NonVacuityA.NV_sat_holds`, `NonVacuityA.NV_a_P0` | Нет | W7 |
| T4c | `GateAComplete.T4c`, `GateAComplete.T4c_unit`, `GateAComplete.T4c_empty`, `GateAComplete.T4c_Q`, `GateAComplete.T4c_basis`, `GateAComplete.T4c_T`, `GateAComplete.T4c_unit_iff`, `GateAComplete.T4c_Q_iff`, `GateAComplete.T4c_T_iff`, `GateAComplete.T4_issued_unique` | Skeleton разобран, `AdmUnit`. Для элементов (`T4c_Q`, `T4c_basis`, `T4c_T` и их `_iff`) ещё «единица выпущена», у `T4_issued_unique` она стоит вместо `AdmUnit`. Для `T4c_empty` ещё `items = ⟨⟩`. `T4c_unit_iff` — нет | W10 |
| T4r | `FirstFailure.T4r`, `FirstFailure.T4r_item`, `FirstFailure.observed_success`, `FirstFailure.T4r_unit_success`, `FirstFailure.T4r_item_success` | Нет. Для одного элемента — skeleton разобран, `AdmUnit`, единица выпущена. `observed_success` верна для любой цепочки, у которой исход каждой строки один, а наблюдаемые причины — ровно её первые отказы | W13 |
| C1, C1r, C2 | `TheoremsCodec.C1r_holds`, `TheoremsCodec.C1_holds`, `TheoremsCodec.C2_holds`, `TheoremsCodec.C2r_holds`, `TheoremsCodec.dec_iff`, `TheoremsCodec.dec_unique`, `TheoremsCodec.codec_unique`, `TheoremsCodec.Lawful_over_holds`, `TheoremsCodec.primitives_lawful`, `TheoremsCodec.registry_sums` | C1 — `Enc`, для `SItem` и `Sk` ещё `2·ℓ + 18 < 2^64`. C2 — нет. Единственность — два разбора с C1 и C2, `Option`, `Pat` и списки — законы для их элементов | W11 |
| C3 и следствия | `TheoremsCodec.C3_holds`, `TheoremsCodec.c3_sitem`, `TheoremsCodec.c3_sk`, `TheoremsCodec.no_prefix`, `TheoremsCodec.sequences_c3`, `TheoremsCodec.concat_injective` | `Enc` обоих значений. Для `no_prefix` ещё C3 для формата, для `sequences_c3` — C3 для каждой части | W11 |
| C4, `obj`, `digest` | `TheoremsObj.C4_holds`, `TheoremsObj.C4_any_holds`, `TheoremsObj.label_ds_inj`, `TheoremsObj.label_short`, `TheoremsObj.Obj_holds`, `TheoremsObj.other_objects`, `TheoremsObj.Digest_holds`, `TheoremsObj.address_first` | C4 — `Enc`. Для любых меток — они различны и короче `2^64`. Отказ на чужом номере — оба номера меньше `2^64`. `digest` — `\|Hash(b)\| = ℓ` | W11 |
| C5 | `TheoremsOrder.C5_holds`, `TheoremsOrder.be_order`, `TheoremsOrder.zero_width`, `TheoremsOrder.C5_sets`, `TheoremsOrder.anchors_by_enc` | `Enc` обоих значений. Для `zero_width` ещё `ℓ = 0`. У `be_order` вместо `Enc` — `x, y < 256^k`, у `C5_sets` — C5 для формата элементов, у `anchors_by_enc` — нет | W11 |
| ENC | `TheoremsEncT.ENC3_holds`, `TheoremsEncT.ENC_holds`, `TheoremsEnc.premises_enc`, `TheoremsEncT.output_read`, `TheoremsEncT.codec_encparams`, `TheoremsEncT.codec_enc` | Посылки A1-r5 §15 о параметрах и входах | W11 |

<!-- /rocq-names -->

Определения, которые аудит W8 тоже относит к целям, и регрессию `typed_revision_*` смотри в [его таблицах](../w8/AUDIT.md#1-цели-w0w7-и-граница-18).

## 2. E0b

Строки идут по [перечню для заморозки](../../../../research/evidence-agent/e0b-review/README.md#перечень-для-заморозки). Из 14 его разделов двенадцать записаны формулами, они в 2.1–2.3. «Внешние предпосылки» разобраны в [разделе 3](#3-предпосылки-и-границы), «Соответствие A1-r5» — правило чтения, оно учтено в определениях.

### 2.1. Определения

Здесь все определения семи модулей спецификации и те функции `gate_b`, которые названы в тексте. Имена, которых нет в E0B.md, — части записанной там формулы.

<!-- rocq-names: definitions -->

| Раздел | Имя в E0B.md → имя в Rocq |
|---|---|
| Перевод и отчёт | `CC` → `ReviewSpec.CC`. `canonT` → `ReviewSpec.canonT`. `ccOf` → `AdmissibleB.cc_of` для перевода E0a, `AdmissibleB.cc_b` для перевода E0b. 𝒫_b → принятая `W2Types.GateParams` и `ReviewSpec.ReviewParams` (`claim`, `sig_ok`). `Body` → `ReviewSpec.Body` |
| Отчёты, события и реестр | `ReviewSpec.ReportId`, `ReviewSpec.Verdict`, `ReviewSpec.ReportCore`, `ReviewSpec.Report`, `ReviewSpec.Action`, `ReviewSpec.EventCore`, `ReviewSpec.Event`, `ReviewSpec.Registry`. `Row` → `ReviewSpec.RegRow`, его части `ReviewSpec.row_w`, `ReviewSpec.row_key`. Пять меток → `CodecSpecB.LabelB`, `CodecSpecB.labelB_ds`. Адреса → `CodecSpecB.claim_id`, `CodecSpecB.report_id`, `CodecSpecB.event_id`, `CodecSpecB.note_id`, `CodecSpecB.key_id`, `CodecSpecB.registry_id` |
| Полномочия | `Grant` → `ReviewSpec.grants` через `ReviewSpec.Holds`, `ReviewSpec.holds_dec`. `ReviewSpec.Known`, `ReviewSpec.RevK`, `ReviewSpec.Trusted`, `ReviewSpec.KnownR`, `ReviewSpec.TrustR`, `ReviewSpec.Authentic`, `ReviewSpec.Right`, `ReviewSpec.KnownE`, `ReviewSpec.TrustE` |
| Сила отчёта | `ReviewSpec.Listed`, `ReviewSpec.Named`, `ReviewSpec.Objection`, `ReviewSpec.Disowned`, `ReviewSpec.AccOn`, `ReviewSpec.Answered`, `ReviewSpec.NegOn`. Общая часть `AccOn` и `Opens` → `ReviewSpec.Accepts` |
| Статус перевода | `TSt_b` → `ReviewSpec.TStB`, решение → `ReviewSpec.Outcome` с причинами `ReviewSpec.ReviewReason`. `ReviewSpec.Has`, `ReviewSpec.ValidAcc`, `ReviewSpec.VSet` с порядком `ReviewSpec.PairLt`, `ReviewSpec.Neg`, `ReviewSpec.Status`. `Ends` → `AdmissibleB.Ends` |
| Функция gate_b | `gate_b` → `GateB.gate_b`, `review` → `GateB.review`, `dec_b` → `GateB.dec_b`, поиск q → `GateB.basis_in`. `st_b` → `ReviewAlg.st_b`, `end_b` → `ReviewAlg.end_b`. `Reason_b` → `AdmissibleB.ReasonB`, `TransOut_b` → `AdmissibleB.TransOutB`, `Decision_b` → `AdmissibleB.DecisionB`, `Item_b` → `AdmissibleB.ItemB`, `Unit_b` → `AdmissibleB.UnitB`, `is_fact` → `AdmissibleB.is_fact_b`. ι → `AdmissibleB.iota`, `AdmissibleB.iota_st`, `AdmissibleB.iota_dec`, `AdmissibleB.on_items`. `τ[st, vu]` → `AdmissibleB.with_status` |
| Предикат допустимости, наблюдения | `AdmT_b` → `AdmissibleB.AdmT_b`, `Admissible_b` → `AdmissibleB.Admissible_b`. `StatusOK` и срок стоят в `AdmissibleB.AT8b`, срок — через `AdmissibleB.EndOK`. AT1 → `AdmissibleB.AT1b`, цитаты и блоки E0a → `AdmissibleB.as_a`. `lab` → `ViewSpecB.lab_b`, `ViewSpecB.protocols`. `hiQ` → `ViewSpecB.HiItemB`, `ViewSpecB.HiUnitB`, `ViewSpecB.hi_item_b`, `ViewSpecB.hiQ_b`. `view` → `ViewSpecB.BlockB`, `ViewSpecB.TB_of_b`, `ViewSpecB.blk_b`, `ViewSpecB.ViewB`, `ViewSpecB.is_head_b`, `ViewSpecB.refers_to_b`, `ViewSpecB.view_with_b`, `ViewSpecB.view_b`, `ViewSpecB.flat_b`, `ViewSpecB.blk_t_b`, `ViewSpecB.view_t_b`, `ViewSpecB.pid_of_b`, `ViewSpecB.shape_b`. ι на них → `ViewSpecB.iota_hi_item`, `ViewSpecB.iota_hi`, `ViewSpecB.iota_blk`, `ViewSpecB.iota_view` |
| Кодирование | Таблицы → `CodecSpecB.fVerdict`, `CodecSpecB.fReviewReason`, `CodecSpecB.fReasonB`, `CodecSpecB.fCC`, `CodecSpecB.fReportCore`, `CodecSpecB.fReport`, `CodecSpecB.fAction`, `CodecSpecB.fEventCore`, `CodecSpecB.fEvent`, `CodecSpecB.fRegRow`, `CodecSpecB.fRegistry`, `CodecSpecB.fTStB`, `CodecSpecB.fTransOutB`, `CodecSpecB.fDecisionB`, `CodecSpecB.fItemB`, `CodecSpecB.fUnitB`, `CodecSpecB.TyB`, `CodecSpecB.denB`, `CodecSpecB.fmtB`. Метки → `CodecSpecB.LabelTyB`, `CodecSpecB.labelB_fmt`, `CodecSpecB.reserved_labelsB`, `CodecSpecB.objB`, `CodecSpecB.digestB`. `dRv` → `CodecSpecB.dRv`. Подпись строки → `CodecSpecB.body_obj`, `CodecSpecB.EncBody`, `CodecSpecB.sig_bytes`, `CodecSpecB.Signature`, `CodecSpecB.SigOk`. Законы → `CodecSpecB.C1_codecB`, `CodecSpecB.C1r_codecB`, `CodecSpecB.C2_codecB`, `CodecSpecB.C3_codecB`, `CodecSpecB.C4_codecB`. ENC_b → `CodecSpecB.R_ENC_b` |
| Свойства | `ReviewSpec.Opens`. «Не выше» из FALL → `ReviewSpec.Below`. Условие PART → `ReviewSpec.Part`, `ReviewSpec.Concerns`. Условия LOC → `TheoremsForce.SameOn`, `TheoremsForce.SameBy`. «Ключом подписана строка» из ROT → `TheoremsForce.SignedRow` |
| Теоремы | `U_a` → `GateA.gate_a`, `U_b` → `GateB.gate_b` на том же входе. Перевод и решение на месте `i` → `StatementsB.Releases`, `StatementsB.ReleasesB`, `StatementsB.at_b`. Следствия T4_b → `StatementsB.Unopposed`, `StatementsB.Stands`, `StatementsB.Held`, `StatementsB.Attested`. T4c_b → `StatementsB.Complete`. T4r_b → `StatementsB.quotes_of`, `StatementsB.TS9b`, `StatementsB.First_b`, `StatementsB.Reasons`. DET → `StatementsB.Meets`. STAB_b → `StatementsB.with_time`, `StatementsB.HasEnd`, `StatementsB.Stays`, `StatementsB.Stable`. CONS → `StatementsB.NoReports`, `StatementsB.KeepsUnreviewed`, `StatementsB.OnlyTranslations`. T1′_b → `T5AdmissibleB.T1_of`, `T5AdmissibleB.T1b_h`. T5_b → `T5AdmissibleB.T5b_b`, `T5AdmissibleB.T5b_c`, `T5AdmissibleB.T5b_e`, `T5AdmissibleB.T5b_cde`, `T5AdmissibleB.T5b_f0`, `T5AdmissibleB.T5b_f1`, `T5AdmissibleB.T5b_f2`, `T5AdmissibleB.T5b_f3`, `T5AdmissibleB.T5b_f4`, `T5AdmissibleB.T5b_f5`, `T5AdmissibleB.T5b_f6`, `T5AdmissibleB.T5b_f` |
| Непустота | `Signed` → `RegistrySpec.SignedR`, `RegistrySpec.SignedE`. `Acc` → `RegistrySpec.SignedAccept`. `cc₀` → `RegistrySpec.cc0`. NV-SIG_b → `RegistrySpec.NV_SIG_b`. Π′ → `StatementsB.reissue`, `StatementsB.with_policy`. `Hash₀` → `NonVacuityB.sum_hash`, `claim₀` и `sig_ok` → `NonVacuityB.rv_w`, `verify₀` → `NonVacuityB.same_object`. КР-03 → `NonVacuityB.kr03` |
| Обязательства | S7 → `ReviewSpec.S7`, `ReviewSpec.Kept`, `ReviewSpec.Extends`, `ReviewSpec.auth_triple`, `ReviewSpec.NewTriples`. `after` → `ReviewSpec.After`. `ReviewSpec.Owned`. S8 → `RegistrySpec.row_body`, `RegistrySpec.with_row`, `RegistrySpec.Follows`, `RegistrySpec.Formed`, `RegistrySpec.Refers`, `RegistrySpec.Joins`, `RegistrySpec.RowOk`, `RegistrySpec.Continues`. `Fits` → `RegistrySpec.PairFits`. Достижимые и опубликованные пары → `RegistrySpec.Step`, `RegistrySpec.Reachable`, `RegistrySpec.Published`, к моменту `t` — `RegistrySpec.By`, `RegistrySpec.PublishedBy` |

<!-- /rocq-names -->

В замыкании импортов первых шести модулей (`ReviewSpec`, `AdmissibleB`, `ViewSpecB`, `CodecSpecB`, `RegistrySpec`, `StatementsB`) нет `GateA*`, `GateB*`, `*Alg`, `*Refl` и `Theorems*`. `T5AdmissibleB` получает `*Alg` и `*Refl` только через принятые `T1Admissible` и `T5Admissible`. Так записано правило независимости.

### 2.2. Утверждения о правилах, реестре и кодировании

Все утверждения верны для любых 𝒫_b, а те, где есть адреса, — и для любых `Hash` и `n`. «Опирается на» — ближайшие из утверждений разделов 1.2, 2.2 и 2.3, найденные в доказательстве командой `Print Opaque Dependencies`. В строке с несколькими именами — опоры всех её теорем, кроме них самих. Прочерк — только определения и вспомогательные леммы.

<!-- rocq-names: properties -->

| Утверждение | Имя в Rocq | Посылки | Опирается на |
|---|---|---|---|
| BIND | `TheoremsForce.BIND`, `TheoremsForce.claim_of_the_unit` | Равенство двух `canonT`. Для второго — AT8 | — |
| ANS | `TheoremsForce.every_objection_is_answered`, `TheoremsStatus.admitted_is_answered` | Ни для одного отчёта нет `NegOn`. Для статуса — статус допущен | `accs_ref` |
| AUTH | `TheoremsForce.authority_never_opens` | Строки те же, оба списка изменены по S7 | — |
| TRUST | `TheoremsForce.trust_until_revoked` | Оба списка изменены по S7, строка из Γ | — |
| ROT | `TheoremsForce.rotation_changes_nothing`, `TheoremsStatus.rotation_keeps_the_status` | Условия AUTH. Если ключом подписана строка Γ и он отозван в Γ′, он отозван и в Γ. Ключами новых записей не подписана ни одна строка Γ. «Подписана» — подпись строки верна, `SignedRow`. Для статуса ещё `ppid = pid` у обеих пар | — |
| CLOSE | `TheoremsForce.only_an_opening_row_opens` | Π и редакторы те же, строки добавлены в конец, ни для одной из них нет `Opens′` | — |
| LOC | `TheoremsForce.accept_is_local`, `TheoremsForce.objection_is_local` | Π и редакторы те же, `SameOn` для отчёта, `SameBy` для автора Accept. Для возражения ещё оба условия у каждого Accept из Γ или Γ′, на который его заменяет событие Γ | — |
| SET | `TheoremsForce.rows_are_a_set` | Π и редакторы те же, множества строк равны | `objection_is_local` |
| ONE | `ReviewRefl.one_branch` | Нет | `status_ref` |
| CALC | `ReviewRefl.accs_ref`, `ReviewRefl.negs_ref`, `ReviewRefl.status_ref`, `ReviewRefl.end_is_computed`, `ReviewRefl.end_b_is_min` | Нет | `LG_1`, `LG_2` |
| HELD | `TheoremsStatus.reviewed_is_held` | `Status(Reviewed V)` | — |
| TIME | `TheoremsStatus.time_withholds_nothing`, `TheoremsStatus.status_holds_until_exp` | Об удержании — нет. О статусе — `t ≤ t′`, каждый срок `Ends` позже `t′` | `status_ref` |
| FALL | `TheoremsStatus.status_never_rises`, `TheoremsStatus.time_never_raises` | `ppid = pid` у обеих пар, `AccOn′ → AccOn` и `NegOn → NegOn′` для этого `cc`, `t ≤ t′`. Для одного времени — только `t ≤ t′` | `status_ref` |
| OPEN | `TheoremsStatus.revision_never_raises` | `ppid = pid` у обеих пар, `Continues`, `t ≤ t′`, ни для одной новой строки нет `Opens′` | `authority_never_opens`, `only_an_opening_row_opens`, `status_never_rises` |
| PART | `TheoremsStatus.part_status_and_ends` | `Part` для `claim(cc)` | — |
| UNIQ | `GateBSound.UNIQ` | `NoDup` по `pid`, два `AdmT_b` с равными прочими аргументами | `L10_4_payload`, `L10_4_record`, `LG_2` |
| DET, единственность | `FirstFailureB.one_output` | `Meets` для двух единиц | — |
| T5_b (f) для списка | `TheoremsB.view_shows_every_element` | Список выровнен как допустимая единица, четыре условия. Их снимает `T5_b_holds` | — |
| ι на наблюдениях, `lab` | `TheoremsCons.hiQ_of_iota`, `TheoremsCons.view_of_iota`, `TheoremsCons.view_t_of_iota`, `TheoremsCons.label_names_the_protocols` | Нет. О метке — `Status(Reviewed V)` | — |
| ACT | `TheoremsRegistry.accepted_rows_act`, `TheoremsRegistry.accepted_objection_acts` | Пара опубликована. О возражении — `Fits` и отрицательный отчёт из Γ | — |
| LAST | `TheoremsRegistry.no_accept_after_an_objection` | `Fits`, `AccOn(a)`, отрицательный отчёт из Γ с тем же `claim` и автором | — |
| RECV | `TheoremsRegistry.later_pair_is_received`, `TheoremsRegistry.published_is_received` | `Fits` прежней пары, достижимость, строки не позже `now`. Для второго — пара опубликована и строки не позже `now` | `revisions_compose` |
| CHAIN | `TheoremsRegistry.revisions_compose`, `TheoremsRegistry.no_way_back`, `TheoremsRegistry.S7_composes`, `TheoremsRegistry.S7_no_way_back` | Два `Continues` подряд или навстречу. Для одного списка — два S7, при соединении все прежние строки остаются | — |
| EXIT | `TheoremsRegistry.the_translation_is_reviewed_again` | `Owned`, `iss` этого Accept позже всех строк, `iss < exp`, `t < exp`. Редактор подписывает любое событие ключом `k₁`. Accept о `cc` с верными адресом и подписью, его автора в отчётах Γ нет, `k₂ ≠ k₁`, оба ключа новые, адрес Accept новый | `one_branch` |
| Разрешимость S7 и S8 | `RegistryRefl.joinsb_ref`, `RegistryRefl.fitsb_ref`, `RegistryRefl.s7b_ref`, `RegistryRefl.one_ownerb_ref`, `RegistryRefl.continuesb_ref` | Нет | — |
| C1–C3 для 15 типов и типов под 20 метками | `TheoremsEncB.C123_b` | `Enc` в C1 и C3, в C2 — нет. Условия на `ℓ` нет | — |
| C4 и метки | `TheoremsEncB.C4_b`, `TheoremsEncB.labels_b_distinct` | `Enc` обоих значений. О метках — нет | `C4_any_holds`, `label_ds_inj` |
| Порядок V | `TheoremsEncB.pairs_by_bytes`, `TheoremsEncB.V_by_bytes` | `Enc` пар | `C5_holds` |
| Прежние байты и адреса | `TheoremsEncB.E0a_keeps_its_bytes`, `TheoremsEncB.old_trans`, `TheoremsEncB.old_input_Rv_keeps_its_bytes`, `TheoremsEncB.old_labels_keep_their_types`, `TheoremsEncB.E0a_keeps_its_addresses` | Нет | — |
| Чтение `obj`, закон адреса | `TheoremsEncB.Obj_b`, `TheoremsEncB.other_objects_b`, `TheoremsEncB.Digest_b` | Отказ на чужой метке — её длина меньше `2^64`, на чужом номере — оба номера меньше `2^64`. Адрес — `\|Hash(b)\| = ℓ` | `label_ds_inj` |
| `dRv` | `TheoremsEncB.input_Rv_tells_the_registry` | `n < 2^64`, `Enc` обоих реестров | — |
| `CC` и коллизия | `TheoremsEncB.released_claims_are_encodable`, `TheoremsEncB.one_claim_two_translations` | `Enc` единицы. Для второго — `\|Hash(b)\| = ℓ`, `Enc` двух разных `CC`, равные адреса | `Digest_b` |
| Основа NV_b (3) | `NonVacuityB.NV_a_i_releases` | `ℓ ≥ 1`, `N_max ≥ 2`, NV-GB, NV-DEC | — |
| SIGN | `NonVacuityB.SIGN_holds`, `NonVacuityB.policy_carries_its_address`, `NonVacuityB.sig_ok_of_reads_the_field` | `\|Hash(b)\| = ℓ`, `SigOk` для `verify`, владелец ключа подписывает любое сообщение, длины `pk` и поля `sig` меньше `2^64`, `Enc` ядра с этим ключом. Для NV-SIG_b ещё `claim(cc₀) < 2^(8·ℓ)`. Об адресе политики — только `\|Hash(b)\| = ℓ`, для третьего — нет | — |
| КР-03 | `NonVacuityB.kr03_meets_the_old_premise`, `NonVacuityB.kr03_has_no_signed_accept`, `NonVacuityB.kr03_refutes_NV_SIG_b` | Нет | — |
| NV_sat_b | `NonVacuityB.NV_sat_b`, `NonVacuityB.witness_is_published`, `NonVacuityB.one_signature_one_row`, `NonVacuityB.one_address_is_not_enough` | Нет. О подписи — `Enc` обоих тел, одна подпись верна для двух ключей и тел | `C4_b`, `sig_ok_of_reads_the_field`, `witness_is_encodable` |

<!-- /rocq-names -->

### 2.3. Утверждения о выходе gate_b

`gate_b` построен поверх принятого `GateA.gate_a`, копии или правки шлюза E0a нет. Поэтому свойства раздела 1 относятся к самому `gate_a`, а свойства E0b — к `gate_b`. Связь между ними — CONS.

<!-- rocq-names: output -->

| Утверждение | Имя в Rocq | Посылки | Опирается на |
|---|---|---|---|
| T4_b | `GateBSound.T4_b` | Нет | `claim_of_the_unit`, `negs_ref`, `T4` |
| Первое следствие T4_b | `GateBSound.T4_b_unopposed` | `gate_b` выпустил перевод с этим `cc` | `release_has_the_status` |
| Второе следствие T4_b | `GateBSound.T4_b_attested`, `GateBSound.T4_b_other_translation` | Перевод выпущен со статусом Reviewed. Для отчёта о другом `CC` — у этой пары `CC` нет коллизии `claim` | `release_has_the_status`, `reviewed_is_held` |
| `cc` и статус выпущенного перевода | `GateBSound.release_has_one_cc`, `GateBSound.release_has_the_status` | Перевод выпущен | `negs_ref`, `T4` |
| T4c_b | `GateBSound.T4c_b` | Skeleton разобран, `AdmUnit` | `status_ref`, `T4_b`, `T4c`, `T4c_Q_iff`, `T4c_T_iff` |
| T4r_b | `FirstFailureB.T4r_b` | Нет. Для элементов — skeleton разобран, `AdmUnit` | `claim_of_the_unit`, `status_ref`, `T4r`, `T4r_item_success` |
| DET | `FirstFailureB.DET` | Нет | `one_output`, `T4c_b`, `T4r_b` |
| T1′_b | `TheoremsB.T1'_b`, `TheoremsB.T1'_b_h` | Единица выпущена, на месте `i` стоит DQ. Для (h) и (h′) — две такие единицы, прочие условия — внутри пунктов, как у T1′ | `STAB_b`, `T1'_full`, `T1'_h`, `T1'_h'` |
| T5_b | `TheoremsB.T5_b_holds`, `TheoremsB.T5_b_to_e` | Единица выпущена | `claim_of_the_unit`, `T1'_b`, `T5`, `view_shows_every_element` |
| T7_b | `TheoremsCons.T7_b`, `TheoremsCons.T7_view_b`, `TheoremsCons.L13_4_1_b` | Равные разборы skeleton, общие 𝒫, M, Π, c и t. Для леммы — единица выпущена, на месте `i` стоит SQ | `L13_4_1`, `reviews_keep_hiQ`, `T4`, `T7`, `T7_view` |
| STAB_b | `TheoremsB.STAB_b` | Единица выпущена, решение со сроком `vu`, `t ≤ t′ < vu` | `STAB_a`, `status_holds_until_exp`, `T4` |
| CONS (1) | `TheoremsCons.CONS_1`, `TheoremsCons.CONS_1_no_reports` | `Γ.ppid = Π.pid`, в Γ нет отчётов о переводах из `U_a`. Для второго — отчётов нет вовсе | `status_ref`, `T4` |
| CONS (2) | `TheoremsCons.CONS_2`, `TheoremsCons.reviews_keep_hiQ` | Нет | `hiQ_of_iota`, `T4` |
| CONS (3), (4) | `TheoremsCons.CONS_3`, `TheoremsCons.CONS_4` | Нет. В (3) — перевод выпущен со статусом Unreviewed | `negs_ref`, `status_ref`, `T4` |
| PART для единицы | `TheoremsCons.rows_about_the_unit_are_enough` | `Part` для `claim` каждого перевода из `U_a` | `part_status_and_ends`, `status_ref`, `T4` |
| ENC_b | `TheoremsEncB.ENC_b` | Посылки ENC и `Enc(Rv)` | `ENC_holds`, `status_ref` |
| NV_b (1) | `NonVacuityB.reviewed_is_reachable`, `NonVacuityB.accept_opens`, `NonVacuityB.reviewed_is_signed` | `gate_a` выпустил перевод с этим `cc`. Для построения пары — `a ∈ Acc(cc,t)`, `pid < 2^(8·ℓ)`. Для третьего — `gate_b` выпустил Reviewed | `published_is_received`, `reviewed_is_held`, `status_ref`, `T4` |
| NV_b (2) | `NonVacuityB.objection_is_answered` | `gate_a` выпустил перевод, `a ∈ Acc(cc,t)`, все условия на `r`, `η` и ключи из E0B.md | `status_ref`, `T4` |
| NV_b (3) | `NonVacuityB.NV_b_holds` | `ℓ ≥ 1`, `N_max ≥ 2`, NV-GB, NV-DEC, NV-SIG_b | `NV_a_i_releases`, `reviewed_is_reachable` |
| NV_a (i)–(iv) при реестре без отчётов | `NonVacuityB.NV_a_with_reviews` | `ℓ ≥ 1`, `N_max ≥ 2`, NV-GB, NV-DEC. Для (iii) ещё NV-FR | `CONS_1_no_reports`, `NV_a_i_holds`, `NV_a_ii_holds`, `NV_a_iii_holds`, `NV_a_iv_holds` |
| SIGN и NV_b (3) вместе | `NonVacuityB.reviewed_by_the_owner_of_a_key` | Посылки NV_b (3) без NV-SIG_b и посылки SIGN | `NV_b_holds`, `SIGN_holds` |
| КР-03 | `NonVacuityB.kr03_is_never_reviewed` | `gate_b` при `sig_ok` из КР-03 выпустил перевод | `reviewed_is_signed` |
| Свидетель кодируем | `NonVacuityB.witness_is_encodable` | Нет | `C2_holds`, `ENC_b` |

<!-- /rocq-names -->

### 2.4. Прочтения

Там, где текст оставляет выбор, в задании записано прочтение и причина — [ROT](../../rocq/W9_STATUS.md#шаг-9e), [ROT для статуса и LOC](../../rocq/W9_STATUS.md#шаг-95), [EXIT](../../rocq/W9_STATUS.md#шаг-910), [NV_b (2), SIGN и NV_sat_b](../../rocq/W9_STATUS.md#шаг-911). По W9-D-03 в NV_b (1)–(3) и NV_sat_b ширина хеша та же, что у шлюза, `s := gp_scheme p`. SIGN верен для любой `s`, а `reviewed_by_the_owner_of_a_key` применяет его при этой.

**Длина подписи в SIGN.** Посылка «длины `pk` и `sig` меньше `2^64`» прочитана как условие на подпись каждого сообщения. Если относить её только к полям `sig` кодируемых ядер, она слабее, и заключение SIGN верно и с ней ([SIGN_by_the_fields](../w9-review/IndependentW9Final3.v#L403) рецензента). Для подписи постоянной длины, в том числе для утверждённой Ed25519, прочтения совпадают. Для `verify₀` посылка кандидата невыполнима, NV-SIG_b там доказана в NV_sat_b без SIGN. Причина выбора — в [разборе W9-R-07](../../rocq/W9_STATUS.md#шаг-9f-третий-разбор).

## 3. Предпосылки и границы

### 3.1. Параметры

Теоремы верны для любых значений параметров, поэтому ни один из них не вводится аксиомой.

| Параметр | Что о нём предполагают теоремы |
|---|---|
| 𝒫 — разбор skeleton и ответа, `gbw`, `kid`, `N_max` | Ничего, кроме NV_a, NV_b (3), NV_sat и ENC. Их посылки — NV-GB, NV-FR, NV-DEC, `N_max ≥ 2` и `EncParams` |
| `claim` из 𝒫_b | Ничего. Второе следствие T4_b о другом `CC` требует, чтобы у этой пары не было коллизии. NV-SIG_b в SIGN — чтобы `claim(cc₀)` имел ширину `ℓ` |
| `sig_ok` из 𝒫_b | Ничего. NV_b требует подписанного Accept, SIGN — связи с `verify` (`SigOk`) |
| `Hash`, `n`, `ℓ` | Адреса — `\|Hash(b)\| = ℓ`. Отказ на чужом номере — `n < 2^64`. Стойкость к коллизиям не предполагается нигде |

### 3.2. Внешние предпосылки

Предпосылки [A1-r5 §17.2](../../../../research/evidence-agent/A1_SPECIFICATION_R5_CANDIDATE.md#172-внешние-предпосылки-и-смысл-теорем-для-системы) и [E0B.md](../../../../research/evidence-agent/E0B.md#внешние-предпосылки) в доказательствах не используются. Без них теорема верна о модели, но не говорит того же о системе. Для результатов E0a они названы в [разделе 4 аудита W8](../w8/AUDIT.md#4-граница-модели). E0b сохраняет их через CONS и добавляет столбец справа.

| Предпосылка | О чём | Что от неё зависит в E0b |
|---|---|---|
| FV-A1, FV-A4, FV-A13 | Хранилище, импорт и манифест соответствуют источнику | То же, что в E0a, — цитата, которую показывает `gate_b` (T1′_b) |
| FV-A2 | Нет коллизий `Hash` | Отчёт относится только к своему переводу, событие — к одному отчёту, подпись — к одному ключу. BIND, второе следствие T4_b, LOC, `one_claim_two_translations` |
| FV-A3, FV-A11 | Подписи рецензентов и редакторов не подделать, ключи защищены, протокол записан | За строкой реестра стоит названный автор. HELD, T4_b, NV_b (1) |
| FV-A5, FV-A17 | Версия Unicode и оракул границ | То же, что в E0a |
| FV-A6, FV-A7 | Верность страниц, Anchor и реестра прав | То же, что в E0a. К рецензиям не относится |
| FV-A8, FV-A15 | Доверенные часы и погрешность не больше `ε`. Даты одного автора возрастают в порядке подписания | Момент приёма `w` и `iss` говорят, что было раньше. TRUST, HELD, LAST, STAB_b |
| FV-A9 | Ядро Rocq, компилятор, ОС | Все результаты |
| FV-A10 | Интерфейс показывает `view` без искажений | T5_b (f), метка `ReviewedBy` |
| FV-A12 | Система правил | В E0 не используется |
| FV-A14, FV-A18 | Посредник провайдера и разбор ответа | Перевод — действительно ответ этой модели, значит, и отчёт о нём. T5_b (e) |
| FV-A16 | Издатель включает в ревизию все принятые строки | Возражение нельзя скрыть. Первое следствие T4_b, HELD |
| FV-A19 | Список ключей выпуска и сведения о ревизиях доставляются без возврата к старым | Новое возражение доходит до выпуска и показа. CHAIN, RECV |

### 3.3. Что остаётся вне модели

| Обязательство | Что уже доказано | За что отвечает реализация или процедура |
|---|---|---|
| S1–S6, S8–S11, R1–R8, PEP-1…PEP-4, V1–V4 из A1-r5 | Свойства E0a для готового входа `gate_a` | Хранилище, часы, доставка, посредник провайдера, повторный показ. Соответствие Rust модели |
| S7 и S8 издателя | Условия разрешимы, принятые строки действуют (ACT), опубликованную пару устройство примет (RECV) | Издатель действительно проверяет эти условия и выпускает ревизию одной транзакцией |
| S8 устройства | Ревизии можно пропускать, возврата нет (CHAIN) | Последняя принятая пара хранится. Отклонённая ревизия не действует, реестра к новой Π нет, пока не придёт верная |
| Один `ReviewerId` у лица | Последствия при этом условии — LAST, HELD, `Disowned` | По данным не проверяется. Отвечает издатель, когда выдаёт полномочие |
| Событие, которое пришло раньше отчёта | Нет | Издатель держит его и сообщает автору, что оно ещё не действует |
| Порядок дат, `claim` и `tlang` из одного `CC` | Возражение того же автора с более поздней датой отменяет Accept (LAST) | Инструмент подписи |
| Вход выпуска и показ | Решение не меняется до срока при том же `Rv` (STAB_b), `dRv` различает реестры, пустой и отсутствующий | `Rv`, Π и `t` из одного снимка, сравнение `dRv` перед подписью и показом |
| Общие `ProvId` и `ModelVer` | Другой `CC` — другой перевод (BIND) | Одинаковое соответствие имён на всех установках. Иначе отчёт относится только к одной из них |

Не механизированы и целями W9 не являются

- N-GR — условное следствие FV-A4, FV-A5 и FV-A17 ([аудит W8](../w8/AUDIT.md#19-не-механизируются));
- прежняя NV_b из A1-r5 §14.6 — опровергнута примером КР-03, её заменяет NV_b из E0B.md;
- T3, E1–E4, семантика перевода, стойкость `Hash` и подписи.

## 4. Примеры и нетривиальность

### 4.1. Вычисленные таблицы

[TablesW9.v](TablesW9.v) печатает таблицы, [tables.py](tables.py) сверяет их с [анализом](../../../../research/evidence-agent/e0b-review/README.md), [check_bytes.py](../../../../research/evidence-agent/e0b-review/check_bytes.py) — байты с E0B.md и CODEC.md.

| Таблица | Имя в Rocq | Строк |
|---|---|---|
| Разбор случаев | `ExamplesB.cases` | 41 |
| Статус по тактам | `ExamplesB.ticks` | 20 |
| Выпуск по тактам | `ExamplesB.releases` | 9 |
| Свидетель NV_b | `NonVacuityB.witness_rows` | 8 |
| Приём строки | `ExamplesS8.admission` | 31 |
| Приём ревизии | `ExamplesS8.reception` | 37 |
| Байты под новыми и расширенными метками | `ExamplesEncB.vectors` | 13 |

Два случая сверх таблиц — `ExamplesB.equal_tick_or_date_is_not_later`. Accept автора возражения, принятый в один такт с ним или датированный тем же временем, силы не получает и после снятия возражения. Третья строка примера показывает, что при более позднем такте и более поздней дате он силу имеет.

В таблице выпусков `gate_b` вычислен целиком, а печатается решение о переводе. Заголовок, цитату и соседний элемент сверяет `ExamplesB.only_the_translation_depends_on_reviews` на выпусках 1, 3, 6 и 7, для любого входа это CONS (4). `ExamplesB.label_of_three_reports` вычисляет метку трёх Accept по двум протоколам. Посылки ENC_b и `Enc` каждого выхода свидетеля доказаны в `NonVacuityB.witness_is_encodable`.

### 4.2. Снятие посылок

В каждой строке остальные посылки выполнены, а заключение ложно.

| Утверждение | Снятая посылка | Имя в Rocq |
|---|---|---|
| ROT | Ключами новых записей не подписана ни одна строка | `OmissionsB.ROT_needs_new_keys` |
| ROT | Новых отзывов нет | `OmissionsB.ROT_needs_no_revocation` |
| TIME | `t′ < e` | `OmissionsB.TIME_needs_an_earlier_moment` |
| PART | В Γ′ вошли события об этих отчётах | `OmissionsB.PART_needs_the_events` |
| CONS (1) | `Γ.ppid = Π.pid` | `OmissionsB.CONS_1_needs_the_policy` |
| CONS (1) | В Γ нет отчётов о переводах из U_a | `OmissionsB.CONS_1_needs_no_reports` |
| ENC_b | `Enc(Rv)` | `OmissionsB.ENC_b_needs_the_registry` |
| NV_b (1) | `a.iss ≤ t` в `Acc` | `OmissionsB.NV_b_needs_the_date` |
| NV_b (2) | `r.repid ≠ a.repid` | `NonVacuityB.one_address_is_not_enough` |
| Второе следствие T4_b | Нет коллизии `claim` | `OmissionsB.T4_b_needs_no_collision` |

### 4.3. Совместность посылок

| Утверждения | Имя в Rocq | Данные |
|---|---|---|
| BIND | `PremisesB.BIND_premise` | Два вызова модели с одним переводом. Для каждого из девяти полей — перевод, который отличается только им |
| ANS, HELD, метка | `PremisesB.ANS_premise` | Возражение есть, на него ответили заменой |
| AUTH, TRUST, FALL | `PremisesB.AUTH_premise` | Два отзыва, ранний конец записи, новые рецензент и редактор |
| ROT | `PremisesB.ROT_premise` | Те же новые лица без отзывов |
| CLOSE | `PremisesB.CLOSE_premise` | Четыре новые строки, ни одна не открывает |
| OPEN | `PremisesB.OPEN_premise` | Изменились оба списка и строки, Reviewed сменился отказом |
| LOC, SET | `PremisesB.LOC_premise`, `PremisesB.LOC_replaced_by_an_objection`, `PremisesB.SET_premise` | В Γ′ нет Contested постороннего рецензента, возражение заменено в обоих реестрах. Пример применяет обе теоремы LOC к своим посылкам. Во втором примере возражение заменено другим возражением, автор которого потом подписал ещё один Reject. Обратный порядок с повтором строк |
| PART, для утверждения и для единицы | `PremisesB.PART_premise` | Убраны отчёт о другом переводе и событие о неизвестном |
| CONS (1) | `PremisesB.CONS_1_premise` | Оба отчёта — о другом переводе |
| Второе следствие T4_b | `PremisesB.T4_b_other_premise` | В реестре есть Accept другого `CC`, в V его нет |
| ACT, LAST | `PremisesB.ACT_premise`, `PremisesB.LAST_premise` | Опубликованная пара с возражением. Reject и более поздний Accept одного автора |
| RECV, CHAIN | `PremisesB.RECV_premise`, `PremisesB.CHAIN_premise` | Три ревизии, между ними меняются списки и строки. Обратный переход отклонён |
| EXIT | `PremisesB.EXIT_premise` | Ключ единственного редактора отозван, возражение в силе |
| C1–C5, чтение `obj`, `dRv` | `PremisesB.Enc_premise` | Значения `vectors` при `ℓ = 32` |
| Коллизия `claim` | `PremisesB.collision_premise` | Два `CC` с переставленными ревизией и поставщиком |
| SIGN | `PremisesB.SIGN_premise` | Подпись в один байт. У схемы свидетеля подпись равна сообщению, её длина не ограничена, и посылка о длине [в принятом прочтении](#24-прочтения) невыполнима |
| TIME, STAB_b | `PremisesB.STAB_premise` | Решения в такты 10 и 12 равны, в такт 13 срок истёк |
| T1′_b, T5_b, T7_b, UNIQ, CONS (3) | `ExamplesB.releases`, `ExamplesB.only_the_translation_depends_on_reviews` | Выпущенные единицы с цитатой на месте 0 и переводом на месте 1 |
| ENC_b, NV_b (1)–(3), NV_a (i)–(iv) | `NonVacuityB.witness_is_encodable`, `NonVacuityB.NV_sat_b` | Свидетель |

Посылки `NonVacuityB.kr03_is_never_reviewed` выполнены при пустом реестре по `NonVacuityB.NV_a_with_reviews`. Встречные `Continues` из `TheoremsRegistry.no_way_back` выполнены только у пары с равными списками и строками, `TheoremsRegistry.continues_itself`.

### 4.4. Где используются прочие посылки

Посылки из раздела 4.2 здесь не повторены. Имя — утверждение или лемма, в доказательство которой входит посылка. Для лемм это место, где она нужна по существу, а в самом утверждении она только передаётся дальше.

| Утверждение | Посылка | Где используется |
|---|---|---|
| BIND | Равенство двух `canonT` | `TheoremsForce.BIND`, поля сравниваются по одному |
| ANS | Ни для одного отчёта нет `NegOn` | `TheoremsForce.every_objection_is_answered`, противоречие с возражением без ответа |
| ANS для статуса | Статус допущен | `TheoremsStatus.admitted_is_answered`, даёт реестр и отсутствие отрицательных отчётов в силе |
| AUTH | Строки те же | `TheoremsForce.authority_by_entries` |
| AUTH | Оба списка изменены по S7 | `TheoremsForce.known_grows` — прежние записи остаются, `TheoremsForce.trusted_shrinks` — новые начинаются позже всех строк |
| TRUST | Оба списка изменены по S7 | `TheoremsForce.trusted_shrinks`, в обратную сторону `TheoremsForce.trusted_keeps` и `TheoremsForce.grants_new` — тройка новой записи новая |
| TRUST | Строка из Γ | `TheoremsForce.trusted_shrinks`, `TheoremsForce.trusted_keeps`, такт строки не позже нового конца записи |
| ROT | Условия AUTH | `TheoremsForce.authority_by_entries`, `TheoremsForce.trust_by_entries`, `TheoremsForce.known_back` |
| ROT для статуса | `ppid = pid` у обеих пар | `TheoremsStatus.same_status` |
| CLOSE | Π и редакторы те же, строки добавлены в конец, нет `Opens′` | `TheoremsForce.only_an_opening_row_opens`. Прежние строки остаются, новая строка в основе силы или ответа была бы открывающей |
| LOC | Редакторы те же | `TheoremsForce.revk_same`, `TheoremsForce.knownE_same` |
| LOC | `SameOn` | `TheoremsForce.named_same`, `TheoremsForce.objection_same` |
| LOC | `SameBy` | `TheoremsForce.disowned_same`. Для возражения оба условия на заменяющий Accept входят через `TheoremsForce.accept_is_local` |
| SET | Редакторы те же, множества строк равны | `TheoremsForce.rows_are_a_set`, из них следуют `SameOn` и `SameBy` для любого отчёта |
| HELD, метка | `Status(Reviewed V)` | `TheoremsStatus.reviewed_is_held`, `TheoremsCons.label_names_the_protocols` |
| TIME | `t ≤ t′`, каждый срок `Ends` позже `t′` | `TheoremsStatus.status_holds_until_exp`, `ValidAcc` в оба момента один и тот же |
| FALL | `ppid = pid` у обеих пар, `AccOn′ → AccOn`, `NegOn → NegOn′`, `t ≤ t′` | `TheoremsStatus.status_never_rises` |
| OPEN | `Continues`, нет `Opens′` | `TheoremsForce.authority_never_opens` для списков, `TheoremsForce.only_an_opening_row_opens` для строк |
| OPEN | `ppid = pid`, `t ≤ t′` | `TheoremsStatus.status_never_rises` |
| PART | Остальные условия `Part` | `TheoremsStatus.part_accept`, `TheoremsStatus.part_objects` |
| PART для единицы | `Part` для `claim` каждого перевода из `U_a` | `TheoremsStatus.part_status_and_ends` |
| UNIQ | `NoDup` по `pid`, два `AdmT_b` | `GateBSound.UNIQ`. По `NoDup` обе цитаты под одним `pid` — один элемент |
| DET | `Meets` для двух единиц | `FirstFailureB.one_output` |
| ACT | Пара опубликована | `TheoremsRegistry.published_acts`, шаг — `TheoremsRegistry.step_keeps` |
| ACT для возражения, LAST | `Fits` | `TheoremsRegistry.accepted_objection_acts`, `TheoremsRegistry.no_accept_after_an_objection`, автор каждой строки известен |
| LAST | `AccOn(a)`, тот же `claim` и автор | `TheoremsRegistry.no_accept_after_an_objection`, иначе верно `Disowned` |
| RECV | `Fits` прежней пары, достижимость | `TheoremsRegistry.step_fits`, `TheoremsRegistry.revisions_compose` |
| RECV | Строки не позже `now` | `TheoremsRegistry.later_shrinks` |
| CHAIN | Два `Continues` подряд | `TheoremsRegistry.S7_joins` |
| CHAIN | Два `Continues` навстречу | `TheoremsRegistry.S7_no_way_back`, `TheoremsRegistry.no_way_back`, длины списков равны |
| EXIT | Все | `TheoremsRegistry.exit_is_reachable`, `TheoremsRegistry.nothing_against`, `TheoremsRegistry.the_accept_is_on`. Подпись любого события — `TheoremsRegistry.signatures` |
| C1–C5 | `Enc` | `CodecTypesReflB.laws_all_b`, `CodecTypesReflB.laws_label_b`, для порядка V — `TheoremsEncB.pairs_by_bytes` |
| Чтение `obj` | Длина чужой метки, оба номера меньше `2^64` | `TheoremsEncB.Obj_b` |
| `dRv`, коллизия `claim` | `n < 2^64`, `Enc`, `\|Hash(b)\| = ℓ` | `TheoremsEncB.input_Rv_tells_the_registry`, `TheoremsEncB.one_claim_two_translations`, `TheoremsEncB.Digest_b` |
| T4_b, следствия | Перевод выпущен, статус Reviewed | `GateBSound.release_has_the_status`, `TheoremsStatus.reviewed_is_held` |
| T4c_b, T4r_b для элементов | Skeleton разобран, `AdmUnit` | `GateAComplete.T4c`, `FirstFailure.T4r` |
| T1′_b, T5_b | Единица выпущена, на месте `i` стоит DQ | `GateBSound.quote_of_a`, `GateBSound.review_ok` |
| T7_b | Равные разборы, общие 𝒫, M, Π, c и t | `TheoremsT7.T7` |
| STAB_b | Единица выпущена, `t ≤ t′ < vu` | `StabA.STAB_a`, `TheoremsStatus.status_holds_until_exp` |
| CONS (3) | Статус Unreviewed | `ReviewRefl.end_unreviewed` |
| ENC_b | Посылки ENC | `TheoremsEncT.ENC_holds` |
| NV_b (1) | `gate_a` выпустил перевод, `a ∈ Acc(cc,t)`, `pid < 2^(8·ℓ)` | `NonVacuityB.accept_opens` |
| NV_b (1), КР-03 | `gate_b` выпустил Reviewed | `NonVacuityB.reviewed_is_signed` |
| NV_b (2) | Условия на `r`, `η` и ключи | `NonVacuityB.history_is_published`, `NonVacuityB.objection_and_answer` |
| NV_b (3), NV_a (i)–(iv) | `ℓ ≥ 1`, `N_max ≥ 2`, NV-GB, NV-DEC, NV-FR | `NonVacuityB.NV_a_i_releases`, `NonVacuityA.NV_a_iii_holds` |
| NV_b (3) | NV-SIG_b | `NonVacuityB.reviewed_is_reachable` |
| SIGN | `\|Hash(b)\| = ℓ`, `SigOk`, владелец подписывает любое сообщение, длины | `NonVacuityB.owner_signs`. Адрес `claim(cc₀)` — `NonVacuityB.owner_accepts` |
| NV_sat_b о подписи | `Enc` обоих тел | `NonVacuityB.one_signature_one_row` |

### 4.5. Мутанты

Все строки [таблицы задания](../../rocq/W9_STATUS.md#мутанты), 71 мутант. Подмена, цель и случай записаны в первом комментарии файла `mutants/<группа>/<мутант>.v`. [run.py](mutants/run.py) собирает каждый на своей копии. Файл мутанта опровергает изменённую формулу без допущений, а первая ошибка сборки лежит внутри доказательства, указанного здесь. Сценарий сверяет таблицу с файлами.

| Где отказ | Группа | Мутанты |
|---|---|---|
| `ReviewRefl.acceptsb_ref` | status | `AcceptAnyLanguage` |
| `ReviewRefl.accs_ref` | status | `KnownAccept`, `TrustedClosing` |
| `ReviewRefl.answered_ref` | status | `AnyReplacement`, `KnownAnswer` |
| `ReviewRefl.authenticb_ref` | status | `AnyKey`, `Unsigned` |
| `ReviewRefl.end_ok` | status | `EndWithoutExp` |
| `ReviewRefl.left_ref` | status | `ByLanguage`, `ByProtocol`, `DisownedNever`, `EarlierOfTwo`, `OnlyDates`, `OnlyMoments`, `SameDate`, `SameTick` |
| `ReviewRefl.objectsb_ref` | status | `ObjectionOneLanguage`, `TrustedObjection` |
| `ReviewRefl.st_b_status` | status | `AcceptWins`, `AnyPolicy`, `NoneIsEmpty` |
| `ReviewRefl.trustedb_ref` | status | `RevokedEntry` |
| `ReviewRefl.valid_pairs_ref` | status | `LastTick` |
| `RegistryRefl.continuesb_ref` | s8 | `ContinuesEditors`, `ContinuesOtherRows`, `ContinuesReviewers` |
| `RegistryRefl.fitsb_ref` | s8 | `FitsAnyOrder`, `FitsFutureRow`, `FitsOtherPolicy`, `FitsSharedKey`, `FitsTwice` |
| `RegistryRefl.formedb_ref` | s8 | `FormedAnyAddress`, `FormedExpired`, `FormedFuture` |
| `RegistryRefl.joinsb_ref` | s8 | `JoinsAnyOrder`, `JoinsDisowned`, `JoinsTwice`, `JoinsUntrusted`, `JoinsUntrustedEvent` |
| `RegistryRefl.keptb_ref` | s8 | `EndsBeforeRows`, `EntryExtended`, `OtherLanguages`, `OtherStart`, `OtherTriple`, `RevocationUndone` |
| `RegistryRefl.namesb_ref` | s8 | `RefersExpired`, `RefersOtherClaim`, `RefersToItself`, `RefersUnknown` |
| `RegistryRefl.newtriplesb_ref` | s8 | `OldTriple` |
| `RegistryRefl.row_okb_ref` | s8 | `FitsUnknownAuthor` |
| `RegistryRefl.s7b_ref` | s8 | `StartsBeforeRows` |
| `TheoremsForce.BIND` | bind | `Glossary`, `Language`, `Length`, `Model`, `Offset`, `Provider`, `Rev`, `Segments`, `Source` |
| `TheoremsEncB.labels_b_distinct` | codec | `OneLabel` |
| `TheoremsEncB.old_reason` | codec | `ReasonNumbers` |
| `FirstFailureB.reason_of_a` | theorems | `ReviewsFirst` |
| `GateBSound.UNIQ` | theorems | `TwoStatuses` |
| `NonVacuityB.accept_opens` | theorems | `WideKey` |
| `TheoremsB.STAB_b` | theorems | `StableToTheEnd` |
| `TheoremsCons.CONS_4` | theorems | `SameEnd` |
| `TheoremsCons.label_names_the_protocols` | theorems | `LabelRepeats` |
| `TheoremsCons.reviews_keep_hiQ` | theorems | `QuoteWithheld` |
| `TheoremsStatus.revision_never_raises` | theorems | `OpenByAnyRow` |
