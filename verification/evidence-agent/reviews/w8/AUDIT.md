# W8 — отчёт аудита E0a

Отчёт о фактическом результате механизации E0a (PROOF_PLAN §3, строка W8; §6.1, §6.3, §6.4). Задание — [W8_STATUS.md](../../rocq/W8_STATUS.md). Норматив — frozen A1-r5 (`e0a-a1-r5-frozen`, blob `ac7cbdb…`) с уточнениями DECISION §10.1–10.2 и errata PROOF_PLAN §6.2. Корпус — принятые исходники W0–W7 (теги `e0a-w0-accepted` … `e0a-w7-accepted`) и модули W8: `ExamplesW8`, `MutantCopiesW8`, `AuditW8`, `AuditE0a`.

Все утверждения о проверках ниже исполняет [reproduce.sh](reproduce.sh) на точном SHA. Номера прогонов, команды и результаты — в итоге [W8_STATUS.md](../../rocq/W8_STATUS.md#итог).

**Машинная сверка таблиц.** Имена Rocq в таблицах записаны как `Модуль.имя` и стоят между пометками `rocq-names`. Сценарий извлекает их и сверяет:
- имена всех таблиц совпадают с перечнем `Print Assumptions` в `AuditE0a.v`, без лишних и пропущенных; каждое даёт `Closed under the global context`;
- имена таблиц целей (разделы 1.1–1.10) совпадают с перечнем `Check`/`Print` в [Statements.v](Statements.v). Его вывод при ширине печати 100 — файл [STATEMENTS.txt](STATEMENTS.txt), который сценарий порождает заново и сравнивает `cmp`;
- раздел 1.11 вместе с целями замыкает ссылки формулировок. Всякое имя модуля корпуса в `STATEMENTS.txt` и в телах декларативных определений раздела 1.11 — цель, определение раздела 1.11 либо конструктор или проекция типа, который есть среди них. Лишних имён в разделе 1.11 нет: каждое упомянуто в этих текстах (ссылка определения на само себя не считается) или служит типом упомянутого конструктора либо проекции.

Это сверки согласованности таблиц с корпусом и полноты относительно формулировок. Полноту таблиц целей относительно PROOF_PLAN §6.1 и §6.3 машина не проверяет: её сверяет рецензия.

`STATEMENTS.txt` — главный объект сверки с frozen A1-r5: доказательство неверной формулировки ничего не гарантирует (AV-12). В нём напечатаны формулировки теорем (`Check`) и тела определений-целей (`Print`): обёртки формулировок (`T1_a`…`T1_g`, `T5_b`, `T5_f0`…`T5_f6`, `NV_a_i` и т. п.), определения §11, §12, §13.4, §13.5 и типы T5(a). Определения W0–W2 (A1-r5 §1–§10) и вспомогательные определения §12, на которые опираются эти формулировки, в файл не входят. Они названы в разделе 1.11; их тела сверены со спецификацией рецензиями W0–W2 и W5 и с тех пор не менялись (побайтная сверка принятых файлов). Это отклонение от цели 2 задания (W8-R-01, решение — в итоге [W8_STATUS.md](../../rocq/W8_STATUS.md#итог)).

**Обозначения.** «Посылки» — антецеденты формулировки в Rocq без префиксов модулей. Условия на выход (`gate_a p env u = UnitOk h items`, позиция элемента) — это не гипотезы о мире, а то, о чём теорема. Гипотезы-допущения есть только у NV_a и NV_sat.

«Охрана формулировки» — то, что отвергло бы другую формулировку цели: мутант определения из её текста или объекта теоремы (`gate_a`), который отвергает сама цель; опровержение мутированной формулировки; независимая регрессия рецензента; пример, вычисляющий определения формулировки; сверка со спецификацией в рецензии. Отвержение мутанта внутри доказательства не доказывает, что мутированная формулировка ложна (W3-I-04). Если в столбце нет мутанта, собственного мутанта у цели нет. «Другие проверки» (разделы 1.1–1.3) — мутанты соседних определений, которые ловит другая лемма, теорема или пример: формулировку этой цели они не охраняют. В разделах 1.4–1.8 другие проверки отмечены в самой строке: мутанты AdmissibleA у T1′ и T5 охраняют мосты от AdmissibleA к цели (`T1_x_of_AQ`, `T5_x_of_AT`), а не её формулировку.

Прогоны CI: W2 46741245797, W3 46772617174 (кандидат) и 46775939994 (независимый), W4 47237527211, W5 47264860413, W6 47468040996, W7 47489743954; W8 — прогон этого кандидата.

## 1. Цели W0–W7 и граница §18

Цели — по PROOF_PLAN §6.1 и §6.3. Статус «доказано» значит: результат входит в корпус, собирается без `Admitted`, `Print Assumptions` закрыт, `rocq check -o` не находит аксиом. Инварианты I1–I13 и то, что остаётся вне модели, — по A1_ANALYSIS §4.7 и A1-r5 §17.2.

<!-- rocq-names: goals -->

### 1.1. W0 (A1-r5 §1–§3)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Охрана формулировки | Другие проверки |
|---|---|---|---|---|---|---|
| Определения W0 (§6.1): конечные данные, порядок, CanonSet, sort_uniq, срез, окна, K1–K8 и wf_K | раздел 1.11 | определения | — | спецификационный TCB §17.3 | рецензии W0; тела не напечатаны (раздел 1.11) | — |
| LG.1, §1.4, §13.5 | `GenericRefl.LG_1` | доказано | нет | опора CanonSet для I2 (UsedSet), I8 | W0: независимая рецензия; `ExamplesW0.canon_nat`; собственного мутанта нет | W2, W3, W8: мутант `compress` — общий примитив; в формулировке LG.1 его нет, мутант ловят RunAnchor и FinalCases |
| LG.2, §1.4, §13.5 | `GenericRefl.LG_2` | доказано | `forall x, ~ R x x`; транзитивность `R` (обобщение: любое строгое отношение, W0-S1-02) | то же | W0: `RegressionW0.LG2_without_comparator` фиксирует обобщённую сигнатуру | — |
| L2.2, §2 | `TextRefl.L2_2` | доказано | `off + len <= length x` | опора T1′(c), I1, I9 | рецензии W0; `ExamplesW0.consistent_locator`; собственного мутанта нет | W4: мутант AQ3 «равные длины» меняет AdmissibleA, отвергнут через T1′(c) |
| L3.1, §3.6 | `ManifestRefl.L3_1` | доказано | `WF_K s g m`; `In e (entries m)`; `In f (entries m)`; `eid e = eid f` | опора T1′(a), I9 | рецензии W0 | — |
| L3.2, §3.6 | `ManifestRefl.L3_2`, `ManifestRefl.interval_subset` | доказано | `WF_K s g m`; `In e`, `In f` в `entries m`; `erev e = erev f`; `interval_subset start n (base e) (length (txt e))` и то же для `f` | опора T1′(h), I9; FV-A4 | W4: `ExamplesW4.cross_manifest_union_violates_K4` | — |
| L3.4, §3.7 | `ManifestRefl.L3_4` | доказано | `length (cl e) <= base e` | закрепляет координаты BoundaryOK, I1 | рецензии W0; мутант рецензии A1-r2 `win(e) := e.txt ++ e.cr` в принятых прогонах не исполнялся | — |
| L3.5, §3.4 | `ManifestRefl.L3_5` | доказано | нет (эквивалентность `wf_K s g m = true <-> WF_K s g m`) | G2, N-U | W0: примеры reject_* в ExamplesW0; W8: `ExamplesW8.b18_WF_K` | — |

### 1.2. W1 (A1-r5 §3–§5)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Охрана формулировки | Другие проверки |
|---|---|---|---|---|---|---|
| Определения W1 (§6.1): граница и bidi §4, свежесть, отзывы, соответствие правил, eval/Permitted, Chg/ChgK, lease/leaseQ | раздел 1.11 | определения | — | спецификационный TCB §17.3 | рецензии W0/W1 и W1 remediation; тела не напечатаны (раздел 1.11) | — |
| L3.8, §3.6 | `BoundaryRefl.L3_8` | доказано | `WF_K s g m`; `In e`, `In f` в `entries m`; `erev e = erev f`; `i <= length (txt e)`; `lo f <= base e + i <= hi f`; `BoundaryOK g e i` | I1 (граница среза); настоящая граница графемы — FV-A4, FV-A5, FV-A17 | W1: независимая рецензия (контрпример M04 вне области, B-17); W8: `ExamplesW8.b18_L3_8` | — |
| L4.1, §4.2 | `BoundaryRefl.L4_1` | доказано | нет (для всех `i`) | I1; FV-A5, FV-A17 | W1: `ExamplesW1Boundary.att_does_not_override_no` и др. | — |
| Отражения §4.3 (§6.3) | `BoundaryRefl.has_Bb_ref`, `BoundaryRefl.inline_safeb_ref`, `BoundaryRefl.bidi_ctrlb_ref` | доказано | нет (эквивалентности для всех `x`) | inline_safe — поле inl у QB (§12.2), I10; FV-A10. bidi_ctrl — запрет в тексте T (TS7, AT6), I7 | W1: `ExamplesW1Boundary.negative_prefix_rejected`, `ExamplesW1Boundary.unmatched_initiator_rejected`; W8: `ExamplesW8.b07_b09_unbalanced_bidi_quotes`; для bidi_ctrl — bidi_control_rejected и direction_marks_allowed в ExamplesW1Boundary; собственного мутанта нет | — |
| L5.1, §5.5 | `PolicyRefl.L5_1` | доказано | нет | I5; FV-A7 | рецензии W1; собственного мутанта нет | W1 remediation: мутант причины `Deny RuleDenied → Deny Revoked` формулировку L5.1 не меняет (Allow не затронут), его отвергает L5.8 |
| L5.2, §5.5 | `PolicyRefl.L5_2` | доказано | `Fresh p t`; `t <= u`; `u < lease p (at_time q t)` | I5, опора STAB_a; FV-A8, FV-A15 | рецензии W1; собственного мутанта нет | W1 remediation: мутант `chg_times` без времён отзыва объекта отвергнут раньше, в `chg_times_ref`; W6: мутанты STAB_a меняют GateA |
| L5.3, §5.5 | `PolicyRefl.L5_3` | доказано | нет | срок Q и T | W3 конечная JS-модель (lease); собственного мутанта нет | W6: мутанты срока меняют GateA |
| L5.4, §5.5 | `PolicyRefl.L5_4` | доказано | нет | G3, TS5; DECISION §10.1 (auth) | W2: `ExamplesA.auth_representability_changes_g3`, `FinalCases` | — |
| L5.6, §5.5 | `PolicyRefl.L5_6` | доказано | нет | G4, I5; FV-A15 | W1: `ExamplesW1Policy.expiry_is_exclusive` | — |
| L5.7, §5.4, §13.5 | `PolicyRefl.L5_7` | доказано | `forall x, In x as_ids <-> P x` | leaseQ, STAB_a; FV-A8 | рецензии W1 (точная посылка о принадлежности as, PROOF_PLAN §6.1); собственного мутанта нет | W6: мутанты leaseQ без отзывов Anchor и Entry меняют вызов в GateA |
| L5.8, §5.3a; аудит четырёх исходов (§6.3) | `PolicyRefl.eval_result_ref`, `PolicyRefl.eval_allow_ref`, `PolicyRefl.eval_rule_denied_ref`, `PolicyRefl.eval_revoked_ref`, `PolicyRefl.eval_unknown_ref` | доказано | нет | QS5, TS8 | W1 remediation: мутант `Deny RuleDenied → Deny Revoked` отвергнут в `eval_result_ref`; W3 конечная JS-модель (policy) | — |
| typed_revision_* (§6.3) | регрессия `IndependentW1R5` (`reviews/w1-remediation`), вне корпуса: typed_revision_separation, typed_revision_boolean, typed_revision_policy | доказано; сценарий собирает регрессию, 3 `Closed`; в отпечаток формулировок не входит | `bounded_digest s (id_nat x)`; `bounded_digest s (id_nat y)`; `x <> y` | I5: typed Pat различает ревизии | рецензия W1 remediation; контрпримеры r4 сохранены побайтно | — |

### 1.3. W2 (A1-r5 §3.5, §5–§10)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Охрана формулировки | Другие проверки |
|---|---|---|---|---|---|---|
| Определения W2 (§6.1): страницы, покрытие, входы, PEP-записи, сегменты, Env, SQ/ST/SX, выходы E0a, точный gate_a с G1–G9, QS1–QS7, TS1–TS9 | раздел 1.11 | определения | — | спецификационный TCB §17.3 | рецензии W2 (архитектурная и заключительная); тела не напечатаны (раздел 1.11); gate_a — алгоритм, см. раздел 1.11 | — |
| L3.3, §3.6 | `PageRefl.L3_3` | доказано | `PgCoh m pi t rv f s n`; `PagesRel … ps`; `PagesRel … qs` | I2; FV-A6 | рецензии W2; собственного мутанта нет | W2 final: под мутантом `compress` PageRefl собирается (L3.3 верна), мутант ловит RunAnchor.compress_pages_run_starts |
| L6.1, §6 | `InputRefl.L6_1` | доказано | нет | G5 | рецензии W2 | — |
| L7.1, §7 | `InputRefl.L7_1` | доказано | нет | G6, N_max | рецензии W2; собственного мутанта нет | W7: мутант `pred N_max` меняет GateA |
| L8.1, §8.2 | `PepRefl.L8_1_bind`, `PepRefl.L8_1_match`, `PepRefl.L8_1_pol` | доказано | нет | I5, I11 (RecBind, RecPol); FV-A14 | W2: `ExamplesA.wrong_range_operation_and_future_decide`; W8: `ExamplesW8.s03_foreign_decision_mismatch` | — |
| L10.1, §10.3 | `SegRefl.L10_1` | доказано | нет | T5(d); FV-A18 | W2 конечная JS-модель (segments); W3 (partition) | — |
| L10.2, §3.5, §10.2 | `PageRefl.L10_2_some`, `PageRefl.L10_2_none` | доказано | нет (без K1, WF_K, n > 0) | I2; FV-A6 | рецензии W2 | W2: `sort` вместо `sort_uniq` отвергнут во вспомогательной `used_ref`; W2 final, W3, W8: мутант `compress` (`firstn 3`) — обе стороны L10.2 проходят, мутант отвергают RunAnchor.compress_pages_run_starts и FinalCases.four_page_runs |
| L10.3, §10.1 | `LookupRefl.L10_3` | доказано | `K1 m` | QS1, T1′(a) | рецензии W2 | — |
| L10.4, TS2, TS4 | `InputRefl.L10_4_payload`, `InputRefl.L10_4_record` | доказано | нет | T5(e) | рецензии W2; собственного мутанта нет | W3: мутанты `key_count` меняют AdmissibleA (`reviews/w3/reproduce.sh:149–150`) |
| Тотальность gate_a, §10.4 | `GateARefl.gate_a_total` | доказано | нет | I8 (детерминизм; ключи идемпотентности — вне) | формулировка верна для любой функции: тотальность даёт сам Rocq (структурная рекурсия, `rocq check -o` без unsafe fixpoints); мутантами не охраняется | W2 final, W2 architecture, W8: мутанты GateA (absolute, response, term, omit_anchor_lease, bypass_display) ловят примеры FinalCases и IndependentW2 |

### 1.4. W3 (A1-r5 §11, §13.2)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Охрана формулировки |
|---|---|---|---|---|---|
| Определения §11: AdmUnit, AQ1–AQ9, AdmQ, PageOK, AT1–AT8, AdmT_a, Admissible_a | `AdmissibleA.AdmUnit`, `AdmissibleA.citation_req`, `AdmissibleA.translation_req`, `AdmissibleA.display_req`, `AdmissibleA.AnchorLt`, `AdmissibleA.PageOK`, `AdmissibleA.QuoteAnchorSet`, `AdmissibleA.AQ1`, `AdmissibleA.AQ2`, `AdmissibleA.AQ3`, `AdmissibleA.AQ4`, `AdmissibleA.AQ5`, `AdmissibleA.AQ6`, `AdmissibleA.AQ7`, `AdmissibleA.AQ8`, `AdmissibleA.AQ9`, `AdmissibleA.AdmQ`, `AdmissibleA.AT1`, `AdmissibleA.AT2`, `AdmissibleA.AT3`, `AdmissibleA.AT4`, `AdmissibleA.AT5`, `AdmissibleA.AT6`, `AdmissibleA.AT7`, `AdmissibleA.AT8`, `AdmissibleA.AdmT_a`, `AdmissibleA.Admissible_a` | определения | — | спецификационный TCB §17.3 | граф: AdmissibleA не достигает `*Alg`, `GateA*`, `*Refl` (guard W3 и сверка W8); W3: 9 мутантов AdmissibleA |
| L11.2, §11 | `AdmissibleAUnique.L11_2_Q`, `AdmissibleAUnique.L11_2_T` | доказано | Q: `AdmQ … s q1`; `AdmQ … s q2` (без WF_K). T: `NoDup (map item_pid items)`; `AdmT_a … tr1`; `AdmT_a … tr2` | функциональность допуска | W3-I-01: пояснение к L11.2-T во frozen-тексте неточно, формула верна; регрессия `IndependentW3` |
| T4, §13.2 | `GateASound.T4` | доказано | нет | безопасность допуска (не полнота, не NV, W2-S2-03) | W3: 13 мутантов; регрессия `IndependentW3`; W3 конечная JS-модель |
| N-U, §13.2 | `GateANegative.N_U` | доказано | `~ exists sk, gp_dec_sk p (sb u) = Some sk /\ AdmUnit p (env_m e) (env_policy e) (env_c e) (env_t e) sk` | G1–G6 | W3: примеры `ExamplesA` (G1–G6) |
| N-Q, §13.2 | `GateANegative.N_Q`, `GateANegative.GateAt` | доказано | `~ AdmQ p (env_m e) (env_policy e) (env_c e) (env_t e) s q` | I1, I2, I5 | W3: мутанты AQ3, AQ7 (`forged_text_rejected`, `shifted_absolute_coordinate_rejected`) |
| N-X, §13.2 | `GateANegative.N_X` | доказано | `GateAt p e u items i (SX id tag bytes) d` | G8 | `ExamplesA.assembled_exact_output` |
| N-T, §13.2 | `GateANegative.N_T` | доказано | `~ AdmT_a p e (pay u) items i s tr` | I5, I11 | W3: мутанты AT2, AT3, AT7, AT8, AT1 |
| N-GR, §13.2 | — | не механизируется: внешнее условное следствие FV-A4, FV-A5, FV-A17; ссылку AT7/TS7 читать как AT6/TS7 (PROOF_PLAN §6.2, W3-I-05) | — | — | — |

### 1.5. W4 (A1-r5 §13.1)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Охрана формулировки |
|---|---|---|---|---|---|
| T1′(a)–(g), §13.1 | `TheoremsA.T1'`, `T1Admissible.T1_a`, `T1Admissible.T1_b`, `T1Admissible.T1_c`, `T1Admissible.T1_d`, `T1Admissible.T1_e`, `T1Admissible.T1_f`, `T1Admissible.T1_g` | доказано | `gate_a p env u = UnitOk h items`; `nth_error items i = Some {\| item_pid := id; item_kind := k; item_dec := DQ q \|}` | I1 (a)–(d), (f); I2 (g); вне: FV-A1, FV-A4, FV-A13, FV-A6, FV-A2 (kid) | регрессия `IndependentW4`. Другие проверки: 10 мутантов W4 правят AdmissibleA и отвергаются в мостах `T1_x_of_AQ*`; опровержения mutant_*_refuted в ExamplesW4 опровергают «AQ_mut → T1_x», а не мутированную T1′ |
| T1′(h), §13.1 | `TheoremsA.T1'_h` | доказано | оба выхода `gate_a … = UnitOk …` с DQ q1, q2; `env_m env1 = env_m env2`; `q_rev q1 = q_rev q2`; `q_aoff q1 = q_aoff q2`; `q_len q1 = q_len q2`; для страниц ещё `env_policy env1 = env_policy env2`, `env_t env1 = env_t env2`, `q_page q1 = Verified f ps1 ids1`, `q_page q2 = Verified f ps2 ids2` | I9; вне: FV-A1 | W4: мутант без ревизии, `ExamplesW4.mutant_h_without_revision_refuted` |
| T1′(h′), §13.1 | `TheoremsA.T1'_h'` | доказано | оба выхода с DQ; `entries mu = entries (env_m env1) ++ entries (env_m env2)`; `K4 mu`; равенство rev, aoff, len | I9 между единицами; вне: FV-A4, S5 | W4: мутант без K4, `ExamplesW4.mutant_h'_without_K4_refuted` |
| T1′(f), третий пункт (закрыт в W6) | `TheoremsW6.T1'_full`, `TheoremsW6.T1'_full_holds`, `TheoremsW6.T1_f_interval`, `TheoremsW6.env_at`, `TheoremsW6.f_interval` | доказано | как у T1′; у `f_interval` ещё `env_t env <= t' < q_vu q` | I5 на сроке; вне: FV-A8, V1–V2 | W4-R-01: IndependentW4.independent_f_interval; регрессия IndependentW6Final.rv_T1_f_third |

### 1.6. W5 (A1-r5 §9, §12.2, §13.3)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Охрана формулировки |
|---|---|---|---|---|---|
| Определения §12.2: blk, lab, flat, view, view_t; T5(a) — закрытые конструкторы | `W2Types.Decision`, `W2Types.Kind`, `W2Types.Item`, `W2Types.Unit`, `W2Types.Reason`, `ViewSpec.QBlock`, `ViewSpec.TBlock`, `ViewSpec.TLabel`, `ViewSpec.Block`, `ViewSpec.Group`, `ViewSpec.inl_of`, `ViewSpec.QB_of`, `ViewSpec.lab`, `ViewSpec.TB_of`, `ViewSpec.blk`, `ViewSpec.is_head`, `ViewSpec.refers_to`, `ViewSpec.view_with`, `ViewSpec.view`, `ViewSpec.flat`, `ViewSpec.blk_t`, `ViewSpec.view_t` | определения; T5(a) — по типам | — | I10, I11 (T5(a)); вне: FV-A10 (UI) | W5: рецензия определений; граф: ViewSpec декларативен (guard W5) |
| T5(b)–(f6), §13.3 | `TheoremsT5.T5`, `T5Admissible.T1'_holds`, `T5Admissible.T5_b`, `T5Admissible.T5_c`, `T5Admissible.T5_d`, `T5Admissible.T5_e`, `T5Admissible.T5_cde`, `T5View.block_pid`, `T5View.T5_f0`, `T5View.T5_f1`, `T5View.T5_f2`, `T5View.T5_f3`, `T5View.T5_f4`, `T5View.T5_f5`, `T5View.shape`, `T5View.T5_f6`, `T5View.T5_f` | доказано | `gate_a p env u = UnitOk h items` | I10 (b), (c), (f); I11 (e); I13 (e); вне: FV-A14, FV-A18 (смысл (e)), D03 (семантика T) | W5: 8 мутантов ViewSpec, опровержения mutant_*_refuted в ExamplesW5; W8: мутанты (f2) и (f5) (W5-R-01), раздел 5. Другие проверки: 2 мутанта W5 правят вспомогательную `T5_f0_list`, 4 — AdmissibleA (мосты `T5_x_of_AT`) |
| T5(b) полная (закрыта в W6) | `TheoremsW6.T5_b_full_gate`, `TheoremsW6.T5_full`, `TheoremsW6.T5_b_full` | доказано | `gate_a p env u = UnitOk h items` | I10 | регрессия IndependentW6Final.rv_T5_b |

### 1.7. W6 (A1-r5 §12.1, §13.4, §13.6)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Охрана формулировки |
|---|---|---|---|---|---|
| Определения hiQ (§12.1) и shape (§13.4) | `HiQSpec.HiItem`, `HiQSpec.HiUnit`, `HiQSpec.hi_item`, `HiQSpec.hiQ`, `HiQSpec.pid_of`, `HiQSpec.shape` | определения | — | спецификационный TCB §17.3 | W6: рецензия определений; мутант hi (`mutant_projection_keeps_T_refuted`) |
| Лемма 13.4.1 | `TheoremsT7.L13_4_1` | доказано | `gate_a p {\| env_m := M; …; env_t := t \|} u = UnitOk h items`; `gp_dec_sk p (sb u) = Some sk`; `nth_error (sk_items sk) i = Some (SQ id ev off len preq)` | I7, T-10 | W6: мутант «соседний Q», `ExamplesW6.mutant_quote_reads_neighbor_refuted`; W8: связь W6-R-05 |
| T7, §13.4 | `TheoremsT7.T7` | доказано | `gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2)` (для всех H1, H2, O1, O2) | I7, I13; вне: prompt injection в выборе skeleton | W6: мутанты hi, O, payload; W8: мутант H (W6-R-02) с опровержением IndependentW6Final.rv_mutant_withhold_by_history_refuted |
| T7-view, §13.4 | `TheoremsT7.T7_view` | доказано | `gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2)` | I7; вне: FV-A10 | W6: мутант хвоста, `ExamplesW6.mutant_tail_by_decision_refuted` |
| STAB_a, §13.6 | `StabA.STAB_a`, `StabA.STAB_a_Q`, `StabA.STAB_a_T` | доказано | `gate_a p {\| …; env_t := t \|} u = UnitOk h items`; `nth_error items i = Some it`; `(exists q, item_dec it = DQ q /\ vu = q_vu q) \/ (exists tr, item_dec it = DT tr /\ vu = tr_vu tr)`; `t <= t' < vu`. У `STAB_a_Q` и `STAB_a_T` посылки свои: `Fresh pi t`; выход `admitQ` (`finishT`) равен DQ (DT); `t <= t' < vu` | I5 на сроке; вне: FV-A8, FV-A15, V1–V2, §16.3 | W6: 4 мутанта (leaseQ ×2, τ.vu, замкнутый интервал), опровержения mutant_*_refuted в ExamplesW6 |

### 1.8. W7 (A1-r5 §13.5)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Охрана формулировки |
|---|---|---|---|---|---|
| Гипотезы NV-GB, NV-FR, NV-DEC, NV-SIG; набор 𝒲; 𝒫₀ | `NonVacuitySpec.NV_GB`, `NonVacuitySpec.NV_FR`, `NonVacuitySpec.sk1`, `NonVacuitySpec.sk2`, `NonVacuitySpec.sk3`, `NonVacuitySpec.sk4`, `NonVacuitySpec.tp0`, `NonVacuitySpec.gs0`, `NonVacuitySpec.NV_DEC`, `NonVacuitySpec.NV_SIG`, `NonVacuityA.gbw0`, `NonVacuityA.dec_sk0`, `NonVacuityA.dec_tp0`, `NonVacuityA.parseT0`, `NonVacuityA.kid0`, `NonVacuityA.sig_ok0`, `NonVacuityA.scheme0`, `NonVacuityA.P0`, `NonVacuityA.HasQuote` | определения | — | NV-DEC для parseT — FV-A18; NV-SIG символическая (КР-03) | W7: рецензия определений; регрессия `IndependentW7` |
| NV_a(i) | `NonVacuityA.NV_a_i_holds`, `NonVacuityA.NV_a_i`, `NonVacuityA.NV_a_i_at` | доказано | `1 <= hash_bytes (gp_scheme p)`; `NV_GB p`; `NV_DEC p`; `2 <= gp_nmax p` | A1-5 (непустой выпуск Q и T) | W7: мутант `pred N_max`, опровержение `ExamplesW7.mutant_nmax_off_by_one_refuted`; без N_max ≥ 2 ложно: `ExamplesW7.NV_a_i_without_nmax_refuted` |
| NV_a(ii) | `NonVacuityA.NV_a_ii_holds`, `NonVacuityA.NV_a_ii`, `NonVacuityA.NV_a_ii_at` | доказано | те же | непустой Verified | W7: мутант «всегда NoClaim»; `IndependentW7Final` (опровержение мутанта 5) |
| NV_a(iii) | `NonVacuityA.NV_a_iii_holds`, `NonVacuityA.NV_a_iii`, `NonVacuityA.NV_a_iii_at` | доказано | те же и `NV_FR p` | ветвь фрагмента с att | W7: мутанты QS3 и att; без NV-FR ложно: `ExamplesW7.NV_a_iii_without_NV_FR_refuted` |
| NV_a(iv) | `NonVacuityA.NV_a_iv_holds`, `NonVacuityA.NV_a_iv`, `NonVacuityA.NV_a_iv_at` | доказано | те же, что у (i) | две страницы (P-02) | W7: мутант `firstn 1`; при ℓ_H = 0 ложно: `ExamplesW7.NV_a_iv_without_width_refuted` |
| NV_sat | `NonVacuityA.NV_sat_holds`, `NonVacuityA.NV_sat` | доказано | нет (∀ C ∃ p, sig_ok) | совместная выполнимость гипотез | W7-R-04: рецензент вывел форму ∃𝒫 ∀C |
| NV_a при 𝒫₀ (§6.2, W7-D-01) | `NonVacuityA.NV_a_P0` | доказано | нет | конкретный непустой вход | W7: witness_*_P0 в ExamplesW7 |

### 1.9. Не механизируются

| Цель | Статус и основание |
|---|---|
| N-GR (§13.2) | внешнее условное следствие FV-A4, FV-A5, FV-A17; ссылку читать как AT6/TS7 (PROOF_PLAN §6.2, W3-I-05) |
| T4c (полнота) | факультативна, W10 (PROOF_PLAN §3); T4 полноту не утверждает (W2-S2-03) |
| Лемма ENC, C1–C5 | задача W11 с кодеком; для P3 не требуется (A1-r5 §18) |
| Историческая NV_b | опровергнута (A1-r5 §14.6, КР-03); не механизируется (PROOF_PLAN §6.2) |

### 1.10. Граница приёмки E0a, A1-r5 §18

| Пункт §18 | Где выполнен | Статус |
|---|---|---|
| T1′ для gate_a | `TheoremsA.T1'`, `TheoremsA.T1'_h`, `TheoremsA.T1'_h'`, `TheoremsW6.T1'_full` | доказано |
| T4 с Admissible_a | `GateASound.T4`, `AdmissibleA.Admissible_a` | доказано |
| T5 | `TheoremsT5.T5`, `TheoremsW6.T5_full` | доказано |
| T7 | `TheoremsT7.T7`, `TheoremsT7.T7_view` | доказано |
| STAB_a (включена явно, A1-r2) | `StabA.STAB_a` | доказано |
| NV_a(i)–(iv) и NV_sat | `NonVacuityA.NV_a_i_holds`, `NonVacuityA.NV_a_ii_holds`, `NonVacuityA.NV_a_iii_holds`, `NonVacuityA.NV_a_iv_holds`, `NonVacuityA.NV_sat_holds` | доказано |
| Лемма 11.2, Лемма 13.4.1 | `AdmissibleAUnique.L11_2_Q`, `AdmissibleAUnique.L11_2_T`, `TheoremsT7.L13_4_1` | доказано |
| Леммы рефлексии и свойства §13.5, включая L3.8, L5.7, LG.1, LG.2 | разделы 1.1–1.3 (L2.2, L3.1–L3.5, L3.8, L4.1, L5.1–L5.4, L5.6–L5.8, L6.1, L7.1, L8.1, L10.1–L10.4, LG.1, LG.2) | доказано |
| N-* как леммы или исполняемые тесты | `GateANegative.N_U`, `GateANegative.N_Q`, `GateANegative.N_X`, `GateANegative.N_T`; отрицательные примеры — раздел 3 | доказано; N-GR — раздел 1.9 |
| Без `Admitted` и с ожидаемым `Print Assumptions` | `AuditE0a` и аудиты W0–W8; `rocq check -o` по всем модулям | проверяет сценарий |
| Факультативно T4c; Лемма ENC (W11) | раздел 1.9 | не механизируется |
| Приёмка реализации E0a (тесты соответствия, R1–R8, отрицательный набор, отчёт о связи) | вне W8 и вне модели | не входит в W0–W8 |

<!-- /rocq-names -->

### 1.11. Определения, на которые опираются формулировки целей

Цели-определения W0–W2 (PROOF_PLAN §6.1) и всё, на что ссылаются формулировки разделов 1.1–1.10, кроме самих целей. Перечень — наименьший замкнутый: сценарий печатает тела декларативных определений этой таблицы (`*Spec`, `Types`, `PolicyTypes`, `W2Types`) и проверяет, что каждое имя корпуса в них и в `STATEMENTS.txt` — цель, имя этой таблицы либо конструктор или проекция типа, который есть среди них. Лишних имён нет: каждое упомянуто в этих текстах не только самим собой или служит типом упомянутого конструктора либо проекции. Конструкторы и проекции не перечислены. Тела алгоритмов в замыкание не входят: их связь со спецификацией дают леммы рефлексии из разделов 1.1–1.3.

Тела этих определений не входят в `STATEMENTS.txt` (W8-R-01). Их сверили со спецификацией рецензии W0–W2 и W5. Принятые файлы с тех пор не менялись, это побайтно проверяют сценарий и `check-package.sh`. Итоговая рецензия W8 (W8-R-01) вручную сверила с §1.4–§9 27 из них и типы `Unit`, `Reason` (теперь цели раздела 1.6), повторная (W8-R-07) — ещё около 45; расхождений нет. `Print Assumptions` по каждому имени — в `AuditE0a`.

<!-- rocq-names: definitions -->

| Пункт A1-r5 | Имена в Rocq | Слой | Охрана |
|---|---|---|---|
| §1–§2: идентификаторы, время, байты, текст, схема (W0) | `TextSpec.bounded`, `TextSpec.bounded_digest`, `TextSpec.bounded_text`, `TextSpec.bounded_width`, `TextSpec.scalar`, `TextSpec.u8`, `TextSpec.utf8len`, `TextSpec.valid`, `Types.AnchorId`, `Types.Byte`, `Types.Bytes`, `Types.EvId`, `Types.FacId`, `Types.gbw_type`, `Types.Id`, `Types.id_nat`, `Types.Id_rec`, `Types.Id_rect`, `Types.IdTag`, `Types.ObjId`, `Types.OriginId`, `Types.PageIdx`, `Types.RevId`, `Types.ReviewerId`, `Types.Scheme`, `Types.Text`, `Types.Time` | декларативный слой | рецензии W0 |
| §1.4: порядок, CanonSet (W0) | `GenericSpec.CanonSet`, `GenericSpec.compress`, `GenericSpec.StrictlySorted`, `GenericSpec.StrictOrder`, `OrderInstances.IdOrder` | декларативный слой; `OrderInstances.IdOrder` — носитель порядка, его тело в замыкание не входит | рецензии W0; LG.1, LG.2 |
| §3: записи, Anchor, манифест, окна, K1–K8, WF_K (W0) | `ManifestSpec.ask`, `ManifestSpec.at_pos`, `ManifestSpec.bounded_anchor`, `ManifestSpec.bounded_entry`, `ManifestSpec.eotb`, `ManifestSpec.hi`, `ManifestSpec.K1`, `ManifestSpec.K2`, `ManifestSpec.K3`, `ManifestSpec.K4`, `ManifestSpec.K5`, `ManifestSpec.K6`, `ManifestSpec.K7`, `ManifestSpec.K8`, `ManifestSpec.lo`, `ManifestSpec.option_bounded`, `ManifestSpec.sot`, `ManifestSpec.sotb`, `ManifestSpec.WF_K`, `ManifestSpec.win`, `Types.Anchor`, `Types.AnchorBasis`, `Types.AnchorStatus`, `Types.Entry`, `Types.Manifest` | декларативный слой | рецензии W0; L3.1–L3.5 |
| §4: оракул границы, BoundaryOK, bidi (W1) | `BoundarySpec.bidi_ctrl`, `BoundarySpec.BoundaryOK`, `BoundarySpec.boundary_oracle`, `BoundarySpec.BoundaryStatus`, `BoundarySpec.delta`, `BoundarySpec.delta_sum`, `BoundarySpec.has_B`, `BoundarySpec.inline_safe`, `BoundarySpec.isolate_balanced`, `BoundarySpec.prefix` | декларативный слой | рецензии W1; L3.8, L4.1, отражения §4.3 |
| §5: политика — типы, свежесть, отзывы, соответствие правил, Permitted, EvalResult, Chg/ChgK, lease/leaseQ, WF_Π (W1) | `PolicySpec.active`, `PolicySpec.bounded_auth`, `PolicySpec.bounded_list`, `PolicySpec.bounded_pat`, `PolicySpec.bounded_policy`, `PolicySpec.bounded_revlist`, `PolicySpec.bounded_rule`, `PolicySpec.Chg`, `PolicySpec.ChgK`, `PolicySpec.EvalResult`, `PolicySpec.Fresh`, `PolicySpec.LeaseOK`, `PolicySpec.LeaseQOK`, `PolicySpec.LiveAllow`, `PolicySpec.LiveDeny`, `PolicySpec.m`, `PolicySpec.matches`, `PolicySpec.MinOK`, `PolicySpec.mo`, `PolicySpec.Permitted`, `PolicySpec.RevA`, `PolicySpec.RevB`, `PolicySpec.RevE`, `PolicySpec.RevO`, `PolicySpec.RevokedAllow`, `PolicySpec.revoked_at`, `PolicySpec.WF_Policy`, `PolicyTypes.at_time`, `PolicyTypes.AuthEntry`, `PolicyTypes.BasisId`, `PolicyTypes.Effect`, `PolicyTypes.KeyId`, `PolicyTypes.Lang`, `PolicyTypes.Op`, `PolicyTypes.Pat`, `PolicyTypes.Policy`, `PolicyTypes.PolicyDecision`, `PolicyTypes.PolicyId`, `PolicyTypes.PolicyReason`, `PolicyTypes.ProtoId`, `PolicyTypes.ProvId`, `PolicyTypes.PurpId`, `PolicyTypes.Req`, `PolicyTypes.Rule`, `PolicyTypes.RuleId`, `PolicyTypes.SubjId`, `PolicyTypes.TerrId` | декларативный слой | рецензии W1 и W1 remediation; L5.1–L5.8 |
| §3.5, §10.2: страницы и покрытие (W2) | `PageSpec.compress_pages`, `PageSpec.Covered`, `PageSpec.InSpan`, `PageSpec.Live`, `PageSpec.PageAt`, `PageSpec.PagesRel`, `PageSpec.PgCoh`, `PageSpec.UsedSet` | декларативный слой | рецензии W2; L3.3, L10.2 |
| §6–§7: вход — контекст, skeleton, payload, единица (W2) | `InputSpec.bounded_item`, `InputSpec.EarlierQ`, `InputSpec.id_eq_dec`, `InputSpec.key_count`, `InputSpec.kind`, `InputSpec.pid`, `InputSpec.WF_c`, `InputSpec.WF_unit`, `W2Types.Digest`, `W2Types.Env`, `W2Types.GateParams`, `W2Types.ModelVer`, `W2Types.PageRequest`, `W2Types.Payload`, `W2Types.PropId`, `W2Types.RawUnit`, `W2Types.RequestContext`, `W2Types.SItem`, `W2Types.Sk`, `W2Types.TP`, `W2Types.UnitId` | декларативный слой | рецензии W2; L6.1, L7.1, L10.4 |
| §8: записи PEP (W2) | `PepSpec.historical_req`, `PepSpec.RecBind`, `PepSpec.RecOK`, `PepSpec.RecPol`, `W2Types.PepRecord`, `W2Types.RecId` | декларативный слой | рецензии W2; L8.1 |
| §9–§10: сегменты и выходы E0a (W2) | `SegSpec.Partition`, `SegSpec.SegAt`, `W2Types.Header`, `W2Types.is_fact`, `W2Types.PageSt`, `W2Types.QuoteOut`, `W2Types.Seg`, `W2Types.TransOut`, `W2Types.TStA` | декларативный слой | рецензии W2; L10.1; T5(a) — типы `W2Types.Unit`, `W2Types.Reason` напечатаны |
| §12.2: вспомогательные определения view и разрешимость inline_safe (W5) | `ViewSpec.has_B_cons`, `ViewSpec.has_B_dec`, `ViewSpec.inline_safe_dec`, `ViewSpec.Iso`, `ViewSpec.isolate_balanced_iff`, `ViewSpec.prefixes_nonneg`, `ViewSpec.prefixes_nonneg_cons`, `ViewSpec.prefixes_nonneg_dec`, `ViewSpec.prefixes_nonneg_nil`, `ViewSpec.QLabel`, `ViewSpec.View` | декларативный слой; `ViewSpec.isolate_balanced_iff`, `ViewSpec.has_B_cons`, `ViewSpec.prefixes_nonneg_cons`, `ViewSpec.prefixes_nonneg_nil` — леммы, на которые ссылается тело `ViewSpec.inline_safe_dec` | рецензия определений W5 |
| Алгоритмы, которые называют формулировки целей | `BoundaryAlg.bidi_ctrlb`, `BoundaryAlg.bstat`, `BoundaryAlg.has_Bb`, `BoundaryAlg.inline_safeb`, `GateA.admitQ`, `GateA.finishT`, `GateA.gate_a`, `GenericAlg.sort_uniq`, `InputAlg.payload_rows`, `InputAlg.record_rows`, `InputAlg.wf_c`, `InputAlg.wf_unit`, `ManifestAlg.lookup`, `ManifestAlg.wf_K`, `PageAlg.cover`, `PepAlg.rec_bindb`, `PepAlg.rec_matchb`, `PepAlg.rec_polb`, `PolicyAlg.eval`, `PolicyAlg.fresh`, `PolicyAlg.lease`, `PolicyAlg.leaseQ`, `PolicyAlg.wf_policy`, `SegAlg.part`, `TextAlg.slice` | алгоритмы; тела не входят в замыкание | связь со спецификацией — леммы рефлексии: `GenericAlg.sort_uniq` — LG.1; `TextAlg.slice` — L2.2; `ManifestAlg.wf_K` — L3.5; `ManifestAlg.lookup` — L10.3; `BoundaryAlg.bstat` — L4.1 (исход Yes; тело со всеми исходами сверено с §4.2 в повторной рецензии W8); `BoundaryAlg.has_Bb`, `BoundaryAlg.inline_safeb`, `BoundaryAlg.bidi_ctrlb` — отражения §4.3; `PolicyAlg.eval` — L5.1, L5.8; `PolicyAlg.fresh` — L5.6; `PolicyAlg.lease` — L5.3; `PolicyAlg.leaseQ` — L5.7; `PolicyAlg.wf_policy` — L5.4; `PageAlg.cover` — L10.2; `InputAlg.wf_c` — L6.1; `InputAlg.wf_unit` — L7.1; `InputAlg.payload_rows`, `InputAlg.record_rows` — L10.4; `PepAlg.rec_bindb`, `PepAlg.rec_matchb`, `PepAlg.rec_polb` — L8.1; `SegAlg.part` — L10.1. `GateA.gate_a` (§10.4) — объект T1′, T4, T5, T7, STAB_a, NV_a: T4 сверяет его выход с независимым Admissible_a, точность ветвей G1–G9, QS1–QS7, TS1–TS9 — рецензии W2 и примеры с точным выходом; `GateA.admitQ`, `GateA.finishT` — ветви Q и T из STAB_a_Q, STAB_a_T |

<!-- /rocq-names -->

## 2. Non-vacuity

Пункты PROOF_PLAN §5 («Non-vacuity доказывается теоремами NV_a(i)–(iv) и NV_sat…»). Выход при 𝒫₀ вычислен (`vm_compute`) в `ExamplesW7`; срок всех элементов 100, заголовок `⟨uid 1, kid 0, ppid 1, c_w, t 1⟩`.

<!-- rocq-names: audit -->

| Пункт PROOF_PLAN §5 | Теорема | Свидетель (A1_ANALYSIS §4.5) | Выход при 𝒫₀ |
|---|---|---|---|
| Вход с Allowed Q и Allowed unreviewed T | `NonVacuityA.NV_a_i_holds` | `NonVacuityA.env_i`, `NonVacuityA.unit_T`; skeleton `NonVacuitySpec.sk1` | `ExamplesW7.witness_i_P0`: ⟨1, KQ, DQ q⟩ с NoClaim и ⟨2, KT 1, DT τ⟩, τ.st = Unreviewed |
| Вход с проверенной страницей | `NonVacuityA.NV_a_ii_holds` | `NonVacuityA.env_ii` (Anchor `NonVacuityA.a1`), `NonVacuitySpec.sk2` | `ExamplesW7.witness_ii_P0`: q.page = Verified 40 ⟨0⟩ ⟨1⟩ |
| Вход из фрагмента с подтверждённой границей | `NonVacuityA.NV_a_iii_holds` | `NonVacuityA.env_iii` (фрагмент `NonVacuityA.e3`, base 1, att ⟨1⟩), `NonVacuitySpec.sk3` | `ExamplesW7.witness_iii_P0`: q.aoff = 1 ≠ q.off = 0; оракул None, 1 ∈ att |
| Вход с двумя страницами | `NonVacuityA.NV_a_iv_holds` | `NonVacuityA.env_iv` (Anchor `NonVacuityA.a41`, `NonVacuityA.a42`), `NonVacuitySpec.sk4` | `ExamplesW7.witness_iv_P0`: q.page = Verified 40 ⟨0; 1⟩ ⟨1; 2⟩ |
| Совместная выполнимость гипотез | `NonVacuityA.NV_sat_holds` | `NonVacuityA.P0`, `NonVacuityA.sig_ok0` | `NonVacuityA.P0_NV_GB`, `NonVacuityA.P0_NV_FR`, `NonVacuityA.P0_NV_DEC`, `NonVacuityA.sig_ok0_NV_SIG` |
| Конкретный непустой вход (NV_sat + NV_a, §6.2) | `NonVacuityA.NV_a_P0` | `NonVacuityA.P0_domain`: ℓ_H = 1, N_max = 2 | четыре свидетеля выше |
| Запрет обязан давать Withheld | не NV: `GateANegative.N_Q`, `GateANegative.N_T` | — | `ExamplesW7.witness_i_without_display_rule`: без ρ_d T удержан |

## 3. Примеры

Строки таблицы PROOF_PLAN §4 и дополнения A1-r4 из A1_ANALYSIS §7.2. Пример — в модуле и с именем Rocq; если модельного примера нет, указано основание. W8 добавил примеры там, где ни один пример W0–W7 не давал ожидаемого выхода каталога на уровне gate (`ExamplesW8`, точный выход выведен в комментарии к каждому).

| Строка PROOF_PLAN §4 | ID | Пример в Rocq или пометка | Выход |
|---|---|---|---|
| Дубликат EvId / ClaimId | E-01, U-02 | `ExamplesW8.e01_duplicate_evid_rejected_at_gate`, `ExamplesW0.reject_duplicate`; `ExamplesA.duplicated_pid_invalid` | UnitW invalid_snapshot; UnitW invalid_unit |
| Недопустимый скаляр, суррогат | E-02 | `ExamplesW8.e02_non_scalar_rejected_at_gate` | UnitW invalid_snapshot для 0xD800, 0x110000, 0xDFFF в txt, cl, cr; 0x10FFFF проходит |
| Пустой диапазон или выход за границу | E-08 | `ExamplesA.zero_and_out_of_range_span`; `ExamplesA.assembled_exact_output` | bad_span при len 0 и off+len = \|txt\|+1; DQ при off+len = \|txt\| |
| Несовпадающий манифест | E-11 | системный: assemble и S2 (A1-r5 §16.1) | вне модели |
| Неверная текстовая ревизия | E-09 | `ExamplesA.selected_revision_precedes_permissions` | DW context_mismatch |
| Коллизия печатных меток | P-07 | `ExamplesW8.p07_label_collision_keeps_pages` | Verified ⟨12; 14⟩ при одинаковой метке |
| Невалидный Anchor | P-05, P-06 | `ExamplesA.candidate_anchor_ignored`, `ExamplesW8.p05_candidate_and_unavailable_not_used`; `ExamplesA.without_fallback_only_quote_and_basis_are_withheld`, `ExamplesA.anchor_lease_applies_to_fallback`, `ExamplesW4.textonly_conflict_run` | candidate и unavailable не используются; конфликт: TextOnly при fb, иначе unverified_page только у этой Q |
| Запрет citation / translation / external model | Π-02, Π-10, S-05 | `ExamplesA.translation_deny_even_with_display_allow`, `ExamplesW1Policy.deny_overrides_revoked_basis`, `ExamplesW8.pi20_deny_or_object_revocation_over_two_allows`; `ExamplesA.provider_denial_and_missing_derived_display`; `ExamplesA.duplicate_policy_invalid_even_when_identical`, `ExamplesA.stale_at_decide_and_history_missing`, `ExamplesA.wrong_provider_at_decide` | permission_denied; Q выпущен, T удержан; invalid_record |
| Unknown, истечение, отзыв | Π-03, Π-04, Π-05, Π-06 | `ExamplesA.quote_rule_denied_vs_unknown`; `ExamplesA.revoked_basis_outranks_unknown`, `ExamplesW8.pi18_live_allow_survives_basis_revocation`; `ExamplesW1Policy.object_revocation_priority`, `ExamplesW8.pi20_deny_or_object_revocation_over_two_allows`; `ExamplesA.stale_at_exclusive_end`, `ExamplesW8.pi06_policy_before_issue` | permission_unknown; permission_revoked; permission_revoked; UnitW stale_policy при t = iss + Δ и t < iss |
| Смена locale / роли / контекста / диапазона / отчёта / Π | U-10, R-05, E-09, R-03, R-02, R-10 | `ExamplesW8.u10_locale_changes_only_header`; E-09 выше; R-02, R-03, R-05, R-10 — E0b (W9) | решения элементов равны, меняется только h.c; рецензии вне E0a |
| Неподдержанный тип | U-04 | `ExamplesA.assembled_exact_output` | SX → DW unsupported_type, остальные выпущены |
| T не может стать Q | T-11 | по типу (`W2Types.Decision`: DT несёт TransOut, а не QuoteOut) и `T5View.T5_f3_list`; `ExamplesW5.mutant_translation_head_refuted` | TB никогда не FoundFragment и не голова |
| Разный T payload при фиксированном выборе | U-05, T-07 | `ExamplesW6.t7_runs`, `ExamplesW6.t7_positive`; `ExamplesA.malformed_payload_precedes_missing_record` | hiQ равны; удержан только T |
| Неоднозначность нормализации | B-16 | `ExamplesW8.b16_no_normalization` | Q — точная форма NFC и NFD своей ревизии |
| Anchor вне манифеста или с частичным покрытием | P-04, P-03 | `ExamplesA.page_conflict_and_gap` (в модели виден только M.A; хранилище S — системное); `ExamplesW8.p03_partial_cover` | без покрытия None; unverified_page или TextOnly при fb |
| Цитата через границу страниц | P-02 | `ExamplesA.assembled_exact_output` | Verified ⟨12; 14⟩ |
| Срез через кластер «буква + харакат» | B-01 | `ExamplesW4.cluster_runs`, `ExamplesW4.cluster_never_split` | bad_span |
| Граница фрагмента без достаточного контекста | B-03, B-15 | `ExamplesA.unknown_boundary_without_attestation`, `ExamplesW1Boundary.missing_att_is_unknown`; B-15 в модели — тот же ответ None; классы RI и ZWJ реального Unicode — системные (C6, FV-A5, FV-A17) | unverified_boundary |
| Неуравновешенные bidi-символы | B-07, B-08, B-09 | `ExamplesW8.b07_b09_unbalanced_bidi_quotes`; `ExamplesW1Boundary.negative_prefix_rejected`, `ExamplesW1Boundary.unmatched_initiator_rejected` | DQ; QB отдельной группой с iso Block; inl false, false, true |
| Фрагментная Entry с неверным base_offset | E-06, E-05 | `ExamplesW8.e06_wrong_base_offset_rejected_at_gate`, `ExamplesW0.reject_overlap`; `ExamplesW4.fragment_run`, `ExamplesW4.fragment_absolute_coordinate` | invalid_snapshot; aoff = base + off |
| Сегменты T с пропуском, пересечением, выходом за Q | T-02, T-03, T-04 | `ExamplesA.gap_overlap_outside_reversed_and_empty_partitions`, `ExamplesW8.t02_t04_segments_at_gate` | bad_segmentation, Q сохранён |
| T без записи PEP; с чужим или истёкшим решением; с несовпадающим дайджестом ответа | S-02, S-03, S-05, S-07 | `ExamplesA.missing_record`; `ExamplesW8.s03_foreign_decision_mismatch`; S-05 выше; S-07 — системный (дайджеста ответа в модели нет, FV-A14) | missing_record; record_mismatch; invalid_record |
| Невалидный T payload при валидном skeleton | T-07 | `ExamplesA.malformed_payload_precedes_missing_record` | malformed_payload только у T |
| Объект, переданный signer вне границы gate | S-01 | системный (A1-r5 §16.2) | вне модели |
| Повторное использование рецензии после смены K/A/D/Π | R-10 | E0b (W9) | вне E0a |
| Π с истёкшим Δ, в том числе свежая при вычислении и устаревшая к подписи | Π-06, Π-07 | Π-06 выше; Π-07 — системный (подпись, §16.2) | UnitW stale_policy |
| Отказ T при сохранении его Q-основы | T-10 | `ExamplesA.missing_record`, `ExamplesA.revoked_display_basis_preserves_Q`; `TheoremsT7.L13_4_1` | Q выпущен, T удержан |
| Π-18 (+) | Π-18 | `ExamplesW8.pi18_live_allow_survives_basis_revocation`; на уровне eval `ExamplesW1Policy.other_allow_survives_basis_revocation` | DQ (vu 28); без второго Allow — permission_revoked |
| Π-19 (±) | Π-19 | `ExamplesW8.pi19_single_allow_expires_at_until` | при t = until нет DQ (permission_unknown); со вторым Allow DQ (vu 35) |
| Π-20 (−) | Π-20 | `ExamplesW8.pi20_deny_or_object_revocation_over_two_allows` | permission_denied; RevO — permission_revoked |
| B-18 (±) | B-18 | `ExamplesW8.b18_windows`, `ExamplesW8.b18_WF_K`, `ExamplesW8.b18_boundary_ok_differs`, `ExamplesW8.b18_L3_8`, `ExamplesW8.b18_gate` | WF_K; L3.8 верна; BoundaryOK true и false в p = 1; QS3 короткого окна — unverified_boundary, полного — DQ |
| B-19 (±) | B-19 | `ExamplesW8.b19_oracle_always_true_releases_cut_cluster` | модель выпускает «ب» и «َ»; вывод о настоящей границе графемы требует FV-A4, FV-A5, FV-A17 (оракул здесь нарушает FV-A17) |
| B-20 (−) | B-20 | `ExamplesW8.b20_inner_cut_of_Q`; разрез только в T — `ExamplesA.internal_segment_cluster_split_preserves_quote` | Some false на внутреннем разрезе — bad_span; None без att — unverified_boundary; разрез в T — bad_segmentation |

## 4. Граница модели

Что доказано в модели и на чём держится смысл для системы (A1-r5 §16, §17.2). Предпосылки FV-A1…FV-A19 в доказательствах не используются и посылками теорем безопасности не являются; системные обязательства S1–S11, R1–R8, PEP-1…PEP-4, V1–V4 в Rocq не доказываются (PROOF_PLAN §3).

| Результат | Доказано в модели | Держится вне модели |
|---|---|---|
| T1′ (`TheoremsA.T1'`, `TheoremsW6.T1'_full`) | каждый выпущенный DQ — точный срез допустимой Entry с проверенными границами, правами, сроком и заявлением о странице | FV-A1, FV-A4, FV-A13 (q.txt = R[aoff, aoff+len)); FV-A2 (kid); FV-A6 (страница сверх согласованности с M); FV-A5, FV-A17 (настоящая граница графемы); S2, S5, S6 (assemble и хранилище) |
| T4 и N-* (`GateASound.T4`) | всякий выход gate_a удовлетворяет независимому Admissible_a; не полнота и не NV | N-GR — FV-A4, FV-A5, FV-A17; FV-A7 (ter, pur) |
| T5 (`TheoremsT5.T5`, `TheoremsW6.T5_full`) | разделение типов, происхождение T из единственной r, view и view_t | FV-A14 и FV-A18 для прочтения (e) «сегменты — ответ модели»; FV-A10 (UI без искажений); PEP-1…PEP-4 |
| T7, T7-view (`TheoremsT7.T7`, `TheoremsT7.T7_view`) | hiQ и форма групп не зависят от H, O, payload | prompt injection в выборе skeleton (I7); FV-A3, S8 (SIGN-SOUND, I13) |
| STAB_a (`StabA.STAB_a`) | решение элемента неизменно на [t, vu) при тех же входах | FV-A8, FV-A15 (часы, свежесть), FV-A19 (V4); V1–V4, §16.3; S5, S9, S11 |
| NV_a, NV_sat (`NonVacuityA.NV_a_P0`) | символическая непустота выпуска; гипотезы — посылки | FV-A18 (NV-DEC для parseT); NV-SIG символическая, реальная подпись — Enc и W11 (КР-03) |
| Леммы рефлексии (раздел 1) | эквивалентность разрешителей и декларативных предикатов | R1–R8 (лимиты, checked arithmetic, канонические декодеры, снимок); C1–C5 кодека |
| Все результаты | проверены ядром Rocq 9.1.1 (`rocq check -o`) | FV-A9: ядро Rocq, компилятор, ОС — перенос доказательства на исполнение |

FV-A11 и FV-A16 (подлинность отчётов рецензентов, хранилище отчётов только для добавления) относятся к E0b, W9. FV-A12 в E0 не используется (A1-r5 §17.2).

**Инварианты без теорем E0a** (A1_ANALYSIS §4.7). I3 (аннотации не меняют исходник) и I12 (квалификаторы) — вне E0. I4 (независимость языков): tlang входит в T, языки не связаны, отдельной цели нет. I6 (OCR не выдаётся за факсимиле) покрыт частично: страница только по verified Anchor (T1′(g)); alignment и OCR — вне модели.

<!-- /rocq-names -->

## 5. Мутанты и регрессии

**Мутанты W3–W7 не повторяются.** Принятые модули сверены побайтно, их зависимости не менялись, а в принятых прогонах эти мутанты уже отвергнуты: W3 — 13 мутантов и общий `compress` (CI 46772617174); W4 — 12 (CI 47237527211); W5 — 14 (CI 47264860413); W6 — 9 (CI 47468040996); W7 — 5 (CI 47489743954). Сценарии — `reviews/w3/reproduce.sh` … `reviews/w7/reproduce.sh`.

**Мутанты, которые исполняет W8** (сценарий [reproduce.sh](reproduce.sh)):

| Обязательство | Мутант | Где отвергнут | Опровержение мутированной формулировки |
|---|---|---|---|
| DECISION §10.3, PROOF_PLAN §6.4 | GateA: absolute, response, term (тексты `reviews/w2-final/reproduce.sh:207–218`) | `FinalCases`: `fragment_window_and_observed_response` (два), `evidence_revocation_caps_both_leases` | сами примеры с точным выходом |
| то же | общий `compress` (`firstn 3`), `reviews/w2-final/reproduce.sh:221–234` | обе стороны L10.2 и прежние примеры W0–W2 проходят; отвергают `RunAnchor.compress_pages_run_starts`, `FinalCases.four_page_runs` | сама лемма и пример |
| то же | GateA: omit_anchor_lease, bypass_display (`reviews/w2-architecture/reproduce-independent.sh:40–41`) | `IndependentW2`: `independent_fallback_lease`, `independent_no_display` | сами примеры |
| W5-R-01, DECISION §17 | ViewSpec (f2): `refers_to` с обратным условием — TB под чужим QB | `T5_f2_list`, выделенное дословно из `T5View.v` вместе с нужными ему определениями и леммами; принятый `T5View` отвергает мутант раньше, в `T5_f0_list` (W3-I-04, W5-R-02) | `LinkW8.T5_f2_M_refuted` через `IndependentW5Final.independent_mis_not_f2`: на items2 мутант даёт ровно V_mis (`LinkW8.f2_mutant_view_is_V_mis`) |
| то же | ViewSpec (f5): группы в обратном порядке | `T5_f5_list`, выделенное так же; принятый `T5View` — в `T5_f0_list` | `LinkW8.T5_f5_R_refuted` через `IndependentW5Final.independent_rev_not_f5` (V_rev) |
| W6-R-02, DECISION §19 | GateA: Q удерживается при H ≠ [] | `TheoremsT7.T7` | `IndependentW6Final.rv_mutant_withhold_by_history_refuted`; для текстового мутанта — `LinkW8.T7_H_refuted` |

Отвержение внутри целевого доказательства не доказывает ложности мутированной формулировки (W3-I-04); поэтому у каждого мутанта названо опровержение. Полное mutation coverage не заявляется.

**W6-R-05.** Копии `hi_item_keeps`, `release_withholdO`, `release_payloadQ`, `release_neighbor`, `view_tail_by_decision` из `ExamplesW6` — экземпляры параметризованных определений `MutantCopiesW8` (`hi_item_x`, `release_x`, `view_with_x`); леммы `_id` дают исходные определения. Сценарий порождает текстовые мутанты W6 отдельными модулями (`GateAW8O`, `GateAW8P`, `GateAW8N`, `HiQSpecW8K`, `ViewSpecW8T`) с теми же строками, что `reviews/w6/reproduce.sh`. `LinkW8.v` доказывает, что каждый из них совпадает с параметризованной копией (для собственных записей копий — после покомпонентного переноса `conv_*`) и что формулировка его целевой теоремы опровергается опровержением из `ExamplesW6`.

**Регрессии рецензентов** в сценарии: всё из сценария W7 и `IndependentW6Final` (14), `IndependentW7Final` (15), `IndependentW7FinalLink` (6) с генерацией `GateAM1`…`GateAM5` по `reviews/w7-review/reproduce-independent-final.sh`, `LinkW8` (19).

## 6. Известные замечания

- **W3-I-01.** Пояснение к L11.2-T во frozen-тексте (§11) неточно; сама формула верна и механизирована (`AdmissibleAUnique.L11_2_T` с посылкой NoDup pid). Редакционное erratum A1 — вне W8.
- **W3-I-05.** N-GR читать как AT6/TS7. Не механизируется.
- **W3-I-04.** Мутант может отвергаться внутри доказательства, даже когда мутированная формула не ложна; полного mutation coverage нет.
- **W5-D-02.** В модулях, импортирующих `ViewSpec`, проекции `head` и `tail` перекрывают `List.head` и `List.tail`. `STATEMENTS.txt` печатается с полными именами, без импорта, поэтому `ViewSpec.head` в нём однозначно.
- **W6-R-04.** Диапазон строк в комментарии `TheoremsW6.v:15` неточен, верно `IndependentW4.v:171–240`. Исходник не меняется.
- **W7-R-04.** Действий не требуется.
