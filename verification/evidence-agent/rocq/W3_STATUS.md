# W3 — BLOCKED (core verified; expanded mutation audit pending)

Дата: 2026-12-02. Статус разработчика, не независимая приёмка.

Base: `01e179825912ef14ee047519d26e9f121e1c835e`. Current source: `7717344c83832f117128742b42a01f2e56efd9e0`. Frozen A1-r5 and DECISION §10.1–10.2 apply; no accepted W0–W2 sources modified.

## Actual machine evidence

- [CI 46770002709](https://github.com/sidrlab/Idris/actions/runs/46770002709) at 1e87ab8243454648b0af7c37cc50eedbade85337: passed previous selection-reflection error; compiled local quote and translation soundness; failed in finishT_no_Q at line 167 (could not infer Scheme).
- Correction d6fde4c0ef61cb59d8d8eab7d6b1d5cdfb50a3b2 explicitly instantiates destruct expressions. [CI 46771047837](https://github.com/sidrlab/Idris/actions/runs/46771047837): AdmissibleA, AdmissibleAUnique, GateASound and GateANegative compiled. This includes L11.2-Q without WF_K, L11.2-T with exactly NoDup, universal T4, full N-U/N-Q/N-X/N-T catalogue (53 declarations in the core proof layer).
- That run failed in ExamplesW3.v:36 (arithmetic reduction in independent page-conflict witness), before complete assumption/kernel audit. Arithmetic goals made explicit at deefcd602f6ef3c8b0dbf8926eccf1f5265f22df.
- 78/78 theorem/example names in AuditW3 match exact source declarations. Added early separate 7-core-goal assumption/kernel audit, 13 targeted mutation checks and coordinated compress mutation.
- Enhanced script f54a75454917ec42cd4e24cc6035b1dd9c3fad32 had a shell syntax error (CI 46771665429); repaired at ee22a9058f0e4273882bb4b3f0e368c11c0d1918. GateARefl rebuild added in current source to avoid false rejection from stale library digests.
- [CI 46771895273](https://github.com/sidrlab/Idris/actions/runs/46771895273) at current source was observed in_progress.

## CP03: full pristine check and first mutations

[CI 46771458197](https://github.com/sidrlab/Idris/actions/runs/46771458197), source `deefcd602f6ef3c8b0dbf8926eccf1f5265f22df`, job 143085758268: all modules compiled; all 75/75 Print Assumptions outputs closed under the global context; rocq check completed successfully (execution reached subsequent mutation checks); IndependentW1R5, IndependentW2, RunAnchor, FinalCases compiled. Three local declarative mutants rejected at their designated witnesses (strict earlier index, canonical id order, fallback anchor set). The gate mutant bypassing derived_display was rejected by ExamplesA.v:285, but the harness failed to attribute it because an earlier abstract-large-number warning at line 269 was selected instead of the error. Parser fixed at `7717344c83832f117128742b42a01f2e56efd9e0`; actual expanded 78-goal and 13-check mutation run [46772450244](https://github.com/sidrlab/Idris/actions/runs/46772450244) observed in_progress. Shared compress experiment not yet reached in this W3 run. No overall MACHINE PASS.

Current AdmissibleA.v, AdmissibleAUnique.v, GateASound.v, GateANegative.v and W3GateCases.v blobs are identical to those on the 75/75 audited source. 71 protected blobs verified unchanged against W2 accepted base. The three added direct semantic examples have not yet been fully audited. Local Rocq/direct GitHub network unavailable. Remote evidence is distinguished from W2 historical logs.

See [obligations](../reviews/w3/W3_OBLIGATIONS.md), [exact theorem register](../reviews/w3/THEOREM_REGISTER.tsv), [semantic mapping](../reviews/w3/SEMANTIC_CORRESPONDENCE.md), [findings](../reviews/w3/W3_FINDINGS.md), [verification log](../reviews/w3/W3_VERIFICATION.log), [reproduction](../reviews/w3/reproduce.sh).

No ready-for-acceptance PR, no merge, no subsequent stages. Remaining gate: expanded 78/78 assumption and kernel audit, all targeted mutations including shared compress, final semantic review.
