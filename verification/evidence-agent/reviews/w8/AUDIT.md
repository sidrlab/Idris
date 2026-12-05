# W8 — отчёт аудита E0a

Отчёт о фактическом результате механизации E0a (PROOF_PLAN §3, строка W8; §6.1, §6.3, §6.4). Задание — [W8_STATUS.md](../../rocq/W8_STATUS.md). Норматив — frozen A1-r5 (`e0a-a1-r5-frozen`, blob `ac7cbdb…`) с уточнениями DECISION §10.1–10.2 и errata PROOF_PLAN §6.2. Корпус — принятые исходники W0–W7 (теги `e0a-w0-accepted` … `e0a-w7-accepted`) и модули W8: `ExamplesW8`, `MutantCopiesW8`, `AuditW8`, `AuditE0a`.

Все утверждения о проверках ниже исполняет [reproduce.sh](reproduce.sh) на точном SHA. Номера прогонов, команды и результаты — в итоге [W8_STATUS.md](../../rocq/W8_STATUS.md#итог).

**Машинная сверка таблиц.** Имена Rocq в таблицах записаны как `Модуль.имя` и стоят между пометками `rocq-names`. Сценарий извлекает их и сверяет:
- имена всех таблиц совпадают с перечнем `Print Assumptions` в `AuditE0a.v`, без лишних и пропущенных; каждое даёт `Closed under the global context`;
- имена таблицы целей (раздел 1) совпадают с перечнем `Check`/`Print` в [Statements.v](Statements.v). Его вывод при ширине печати 100 — файл [STATEMENTS.txt](STATEMENTS.txt), который сценарий порождает заново и сравнивает `cmp`.

`STATEMENTS.txt` — главный объект сверки с frozen A1-r5: доказательство неверной формулировки ничего не гарантирует (AV-12). В нём напечатаны формулировки теорем и тела определений, через которые они записаны: обёртки формулировок (`T1_a`…`T1_g`, `T5_b`, `T5_f0`…`T5_f6`, `NV_a_i` и т. п.) и предикаты спецификационного TCB §11, §12, §13.5 (A1-r5 §17.3).

**Обозначения.** «Посылки» — антецеденты формулировки в Rocq без префиксов модулей. Условия на выход (`gate_a p env u = UnitOk h items`, позиция элемента) — это не гипотезы о мире, а то, о чём теорема. Гипотезы-допущения есть только у NV_a и NV_sat. Прогоны CI: W2 46741245797, W3 46772617174 (кандидат) и 46775939994 (независимый), W4 47237527211, W5 47264860413, W6 47468040996, W7 47489743954; W8 — прогон этого кандидата.

## 1. Цели W0–W7 и граница §18

Цели — по PROOF_PLAN §6.1 и §6.3. Статус «доказано» значит: результат входит в корпус, собирается без `Admitted`, `Print Assumptions` закрыт, `rocq check -o` не находит аксиом. Инварианты I1–I13 и то, что остаётся вне модели, — по A1_ANALYSIS §4.7 и A1-r5 §17.2.

<!-- rocq-names: goals -->

### 1.1. W0 (A1-r5 §1–§3)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Чем охраняется |
|---|---|---|---|---|---|
| LG.1, §1.4, §13.5 | `GenericRefl.LG_1` | доказано | нет | опора CanonSet для I2 (UsedSet), I8 | W0: независимая рецензия и `RegressionW0`; W2, W3, W8: мутант `compress` проверяет общий примитив |
| LG.2, §1.4, §13.5 | `GenericRefl.LG_2` | доказано | `forall x, ~ R x x`; транзитивность `R` (обобщение: любое строгое отношение, W0-S1-02) | то же | W0: `RegressionW0.LG2_without_comparator` фиксирует обобщённую сигнатуру |
| L2.2, §2 | `TextRefl.L2_2` | доказано | `off + len <= length x` | опора T1′(c), I1, I9 | W4: мутант AQ3 «равные длины» отвергнут через T1′(c) |
| L3.1, §3.6 | `ManifestRefl.L3_1` | доказано | `WF_K s g m`; `In e (entries m)`; `In f (entries m)`; `eid e = eid f` | опора T1′(a), I9 | рецензии W0 |
| L3.2, §3.6 | `ManifestRefl.L3_2`, `ManifestRefl.interval_subset` | доказано | `WF_K s g m`; `In e`, `In f` в `entries m`; `erev e = erev f`; `interval_subset start n (base e) (length (txt e))` и то же для `f` | опора T1′(h), I9; FV-A4 | W4: `ExamplesW4.cross_manifest_union_violates_K4` |
| L3.4, §3.7 | `ManifestRefl.L3_4` | доказано | `length (cl e) <= base e` | закрепляет координаты BoundaryOK, I1 | рецензия A1-r2 (мутант `win(e) := e.txt ++ e.cr`) — в принятых прогонах не исполнялся |
| L3.5, §3.4 | `ManifestRefl.L3_5` | доказано | нет (эквивалентность `wf_K s g m = true <-> WF_K s g m`) | G2, N-U | W0: примеры reject_* в ExamplesW0; W8: `ExamplesW8.b18_WF_K` |

### 1.2. W1 (A1-r5 §3–§5)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Чем охраняется |
|---|---|---|---|---|---|
| L3.8, §3.6 | `BoundaryRefl.L3_8` | доказано | `WF_K s g m`; `In e`, `In f` в `entries m`; `erev e = erev f`; `i <= length (txt e)`; `lo f <= base e + i <= hi f`; `BoundaryOK g e i` | I1 (граница среза); настоящая граница графемы — FV-A4, FV-A5, FV-A17 | W1: независимая рецензия (контрпример M04 вне области, B-17); W8: `ExamplesW8.b18_L3_8` |
| L4.1, §4.2 | `BoundaryRefl.L4_1` | доказано | нет (для всех `i`) | I1; FV-A5, FV-A17 | W1: `ExamplesW1Boundary.att_does_not_override_no` и др. |
| L5.1, §5.5 | `PolicyRefl.L5_1` | доказано | нет | I5; FV-A7 | W1 remediation: мутант причины отвергнут в `eval_result_ref` |
| L5.2, §5.5 | `PolicyRefl.L5_2` | доказано | `Fresh p t`; `t <= u`; `u < lease p (at_time q t)` | I5, опора STAB_a; FV-A8, FV-A15 | W1 remediation: мутант `chg_times_ref`; W6: мутанты STAB_a |
| L5.3, §5.5 | `PolicyRefl.L5_3` | доказано | нет | срок Q и T | W3 конечная JS-модель (lease); W6: мутанты срока |
| L5.4, §5.5 | `PolicyRefl.L5_4` | доказано | нет | G3, TS5; DECISION §10.1 (auth) | W2: `ExamplesA.auth_representability_changes_g3`, `FinalCases` |
| L5.6, §5.5 | `PolicyRefl.L5_6` | доказано | нет | G4, I5; FV-A15 | W1: `ExamplesW1Policy.expiry_is_exclusive` |
| L5.7, §5.4, §13.5 | `PolicyRefl.L5_7` | доказано | `forall x, In x as_ids <-> P x` | leaseQ, STAB_a; FV-A8 | W6: мутанты leaseQ без отзывов Anchor и Entry |
| L5.8, §5.3a (§6.3) | `PolicyRefl.eval_result_ref` | доказано | нет | QS5, TS8 | W1 remediation: мутант `Deny RuleDenied → Deny Revoked`; W3 конечная JS-модель (policy) |

### 1.3. W2 (A1-r5 §3.5, §5–§10)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Чем охраняется |
|---|---|---|---|---|---|
| L3.3, §3.6 | `PageRefl.L3_3` | доказано | `PgCoh m pi t rv f s n`; `PagesRel … ps`; `PagesRel … qs` | I2; FV-A6 | W2 final: RunAnchor.compress_pages_run_starts |
| L6.1, §6 | `InputRefl.L6_1` | доказано | нет | G5 | рецензии W2 |
| L7.1, §7 | `InputRefl.L7_1` | доказано | нет | G6, N_max | W7: мутант `pred N_max` |
| L8.1, §8.2 | `PepRefl.L8_1_bind`, `PepRefl.L8_1_match`, `PepRefl.L8_1_pol` | доказано | нет | I5, I11 (RecBind, RecPol); FV-A14 | W2: `ExamplesA.wrong_range_operation_and_future_decide`; W8: `ExamplesW8.s03_foreign_decision_mismatch` |
| L10.1, §10.3 | `SegRefl.L10_1` | доказано | нет | T5(d); FV-A18 | W2 конечная JS-модель (segments); W3 (partition) |
| L10.2, §3.5, §10.2 | `PageRefl.L10_2_some`, `PageRefl.L10_2_none` | доказано | нет (без K1, WF_K, n > 0) | I2; FV-A6 | W2: `sort` вместо `sort_uniq` отвергнут в `used_ref`; W2 final, W3, W8: мутант `compress` (`firstn 3`) — обе стороны L10.2 проходят, отвергают RunAnchor.compress_pages_run_starts и FinalCases.four_page_runs |
| L10.3, §10.1 | `LookupRefl.L10_3` | доказано | `K1 m` | QS1, T1′(a) | рецензии W2 |
| L10.4, TS2, TS4 | `InputRefl.L10_4_payload`, `InputRefl.L10_4_record` | доказано | нет | T5(e) | W3: мутанты `key_count` |
| Тотальность gate_a, §10.4 | `GateARefl.gate_a_total` | доказано | нет | I8 (детерминизм; ключи идемпотентности — вне) | W2 final, W2 architecture, W8: мутанты GateA (absolute, response, term, omit_anchor_lease, bypass_display) |

### 1.4. W3 (A1-r5 §11, §13.2)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Чем охраняется |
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

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Чем охраняется |
|---|---|---|---|---|---|
| T1′(a)–(g), §13.1 | `TheoremsA.T1'`, `T1Admissible.T1_a`, `T1Admissible.T1_b`, `T1Admissible.T1_c`, `T1Admissible.T1_d`, `T1Admissible.T1_e`, `T1Admissible.T1_f`, `T1Admissible.T1_g` | доказано | `gate_a p env u = UnitOk h items`; `nth_error items i = Some {\| item_pid := id; item_kind := k; item_dec := DQ q \|}` | I1 (a)–(d), (f); I2 (g); вне: FV-A1, FV-A4, FV-A13, FV-A6, FV-A2 (kid) | W4: 10 мутантов AdmissibleA, опровержения mutant_*_refuted в ExamplesW4; регрессия `IndependentW4` |
| T1′(h), §13.1 | `TheoremsA.T1'_h` | доказано | оба выхода `gate_a … = UnitOk …` с DQ q1, q2; `env_m env1 = env_m env2`; `q_rev q1 = q_rev q2`; `q_aoff q1 = q_aoff q2`; `q_len q1 = q_len q2`; для страниц ещё `env_policy env1 = env_policy env2`, `env_t env1 = env_t env2`, `q_page q1 = Verified f ps1 ids1`, `q_page q2 = Verified f ps2 ids2` | I9; вне: FV-A1 | W4: мутант без ревизии, `ExamplesW4.mutant_h_without_revision_refuted` |
| T1′(h′), §13.1 | `TheoremsA.T1'_h'` | доказано | оба выхода с DQ; `entries mu = entries (env_m env1) ++ entries (env_m env2)`; `K4 mu`; равенство rev, aoff, len | I9 между единицами; вне: FV-A4, S5 | W4: мутант без K4, `ExamplesW4.mutant_h'_without_K4_refuted` |
| T1′(f), третий пункт (закрыт в W6) | `TheoremsW6.T1'_full`, `TheoremsW6.T1'_full_holds`, `TheoremsW6.T1_f_interval`, `TheoremsW6.env_at`, `TheoremsW6.f_interval` | доказано | как у T1′; у `f_interval` ещё `env_t env <= t' < q_vu q` | I5 на сроке; вне: FV-A8, V1–V2 | W4-R-01: IndependentW4.independent_f_interval; регрессия IndependentW6Final.rv_T1_f_third |

### 1.6. W5 (A1-r5 §9, §12.2, §13.3)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Чем охраняется |
|---|---|---|---|---|---|
| Определения §12.2: blk, lab, flat, view, view_t; T5(a) — закрытые конструкторы | `W2Types.Decision`, `W2Types.Kind`, `W2Types.Item`, `ViewSpec.QBlock`, `ViewSpec.TBlock`, `ViewSpec.TLabel`, `ViewSpec.Block`, `ViewSpec.Group`, `ViewSpec.inl_of`, `ViewSpec.QB_of`, `ViewSpec.lab`, `ViewSpec.TB_of`, `ViewSpec.blk`, `ViewSpec.is_head`, `ViewSpec.refers_to`, `ViewSpec.view_with`, `ViewSpec.view`, `ViewSpec.flat`, `ViewSpec.blk_t`, `ViewSpec.view_t` | определения; T5(a) — по типам | — | I10, I11 (T5(a)); вне: FV-A10 (UI) | W5: рецензия определений; граф: ViewSpec декларативен (guard W5) |
| T5(b)–(f6), §13.3 | `TheoremsT5.T5`, `T5Admissible.T1'_holds`, `T5Admissible.T5_b`, `T5Admissible.T5_c`, `T5Admissible.T5_d`, `T5Admissible.T5_e`, `T5Admissible.T5_cde`, `T5View.block_pid`, `T5View.T5_f0`, `T5View.T5_f1`, `T5View.T5_f2`, `T5View.T5_f3`, `T5View.T5_f4`, `T5View.T5_f5`, `T5View.shape`, `T5View.T5_f6`, `T5View.T5_f` | доказано | `gate_a p env u = UnitOk h items` | I10 (b), (c), (f); I11 (e); I13 (e); вне: FV-A14, FV-A18 (смысл (e)), D03 (семантика T) | W5: 14 мутантов, опровержения mutant_*_refuted в ExamplesW5; W8: мутанты (f2) и (f5) (W5-R-01), раздел 5 |
| T5(b) полная (закрыта в W6) | `TheoremsW6.T5_b_full_gate`, `TheoremsW6.T5_full`, `TheoremsW6.T5_b_full` | доказано | `gate_a p env u = UnitOk h items` | I10 | регрессия IndependentW6Final.rv_T5_b |

### 1.7. W6 (A1-r5 §12.1, §13.4, §13.6)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Чем охраняется |
|---|---|---|---|---|---|
| Определения hiQ (§12.1) и shape (§13.4) | `HiQSpec.HiItem`, `HiQSpec.HiUnit`, `HiQSpec.hi_item`, `HiQSpec.hiQ`, `HiQSpec.pid_of`, `HiQSpec.shape` | определения | — | спецификационный TCB §17.3 | W6: рецензия определений; мутант hi (`mutant_projection_keeps_T_refuted`) |
| Лемма 13.4.1 | `TheoremsT7.L13_4_1` | доказано | `gate_a p {\| env_m := M; …; env_t := t \|} u = UnitOk h items`; `gp_dec_sk p (sb u) = Some sk`; `nth_error (sk_items sk) i = Some (SQ id ev off len preq)` | I7, T-10 | W6: мутант «соседний Q», `ExamplesW6.mutant_quote_reads_neighbor_refuted`; W8: связь W6-R-05 |
| T7, §13.4 | `TheoremsT7.T7` | доказано | `gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2)` (для всех H1, H2, O1, O2) | I7, I13; вне: prompt injection в выборе skeleton | W6: мутанты hi, O, payload; W8: мутант H (W6-R-02) с опровержением IndependentW6Final.rv_mutant_withhold_by_history_refuted |
| T7-view, §13.4 | `TheoremsT7.T7_view` | доказано | `gp_dec_sk p (sb u1) = gp_dec_sk p (sb u2)` | I7; вне: FV-A10 | W6: мутант хвоста, `ExamplesW6.mutant_tail_by_decision_refuted` |
| STAB_a, §13.6 | `StabA.STAB_a`, `StabA.STAB_a_Q`, `StabA.STAB_a_T` | доказано | `gate_a p {\| …; env_t := t \|} u = UnitOk h items`; `nth_error items i = Some it`; `(exists q, item_dec it = DQ q /\ vu = q_vu q) \/ (exists tr, item_dec it = DT tr /\ vu = tr_vu tr)`; `t <= t' < vu` | I5 на сроке; вне: FV-A8, FV-A15, V1–V2, §16.3 | W6: 4 мутанта (leaseQ ×2, τ.vu, замкнутый интервал), опровержения mutant_*_refuted в ExamplesW6 |

### 1.8. W7 (A1-r5 §13.5)

| Цель | Имя в Rocq | Статус | Посылки | Инвариант; вне модели | Чем охраняется |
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
