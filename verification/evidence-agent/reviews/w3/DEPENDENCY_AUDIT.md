# W3 — dependency and content audit

Static analysis on candidate `ce73bf5ba7d0655f77c83dd201ad72dace0de44f`; the AdmissibleA.v content is unchanged from the initial source audit at c58296cba03fa3e266f566fe189a7b8aa5a0cc2d. This is a source-level result, not rocq dep execution.

| Module | Local direct imports |
|---|---|
| AdmissibleA | Types PolicyTypes W2Types TextSpec ManifestSpec BoundarySpec PolicySpec GenericSpec PageSpec InputSpec PepSpec SegSpec |
| Types | — |
| PolicyTypes | Types |
| W2Types | Types PolicyTypes |
| TextSpec | Types |
| ManifestSpec | Types TextSpec |
| BoundarySpec | Types ManifestSpec |
| PolicySpec | Types TextSpec PolicyTypes |
| GenericSpec | — |
| PageSpec | Types GenericSpec OrderInstances PolicyTypes PolicySpec |
| InputSpec | Types W2Types TextSpec |
| PepSpec | Types PolicyTypes PolicySpec W2Types InputSpec |
| SegSpec | W2Types PageSpec |
| OrderInstances | Types GenericSpec |

Closure: 14 local nodes including root. No Alg, Refl or GateA in closure. Direct source scan after removing comments found no lookup, bstat, eval, cover, used, part, lease, leaseQ, slice, sort, sort_uniq, admitQ, admitT, gate_a, gate_b, wf_* or ReleaseResult/segments_ref references.

Content inspection:
- AdmUnit uses full WF_Policy (including auth representability) and other frozen declarative WF predicates.
- AQ1 is an explicit unique-entry relation and RevE; AQ2 arithmetic; AQ3 list decomposition, not slice; AQ4 BoundaryOK at relative coordinates; AQ5 selection; AQ6 explicit mkReq citation and Permitted; AQ7 all provenance fields; AQ8 coverage/coherence/PagesRel/CanonSet; AQ9 LeaseQOK on a relation dependent on requested fac, not page status.
- AT1 uses strict earlier index and exact Q constructor. AT2/3 use key_count=1 plus membership and decoder / record id. AT4 uses RecOK and language; its selected historic policy WF includes auth. AT5 is the parseT parameter. AT6 uses Partition, source membership/id, relative boundary, valid nonempty target and no bidi_ctrl. AT7 uses both Permitted/LeaseOK relations. AT8 binds the entire closed translation constructor, including Q expiry.
- Admissible_a does not call any implementation; header and exact ordered pid/kind map and indexed implications are independent. UnitW is intentionally unrestricted.

Inherited shared spec TCB: typed ids/projections, lists/nat, window/oracle helpers, key_count, CanonSet order, compress (through PagesRel). A graph pass alone does not certify correctness of these definitions. W2-S2-01 established a coordinated compress truncation can preserve L10.2. The new reproduction script rebuilds both sides after the same mutation and checks RunAnchor / FinalCases independently. The result of that execution is OPEN. Direct ExamplesW3 witnesses separately check overlap, coordinate distinction, duplicate canonical ids, second live Allow, exact multiplicity, conflict and fallback anchor dependency.

The machine script additionally invokes rocq dep and walks the actual transitive graph against the whitelist. That step is not yet verified. This static audit does not authorize acceptance.

## Actual machine observation
CI 46769006094 at ce73bf5ba7d0655f77c83dd201ad72dace0de44f, Rocq 9.1.1, printed 'W3 transitive dependency guard passed' before compiling AdmissibleA and AdmissibleAUnique successfully. The run then failed in GateASound proof script; this does not invalidate the observed graph check. Corrected candidate cdb80b66f88c8325fbbca5ebaca433a1f70b02e0 changes only a tactic in GateASound relative to that source candidate (plus documentation). No completed corrected run observed yet.

## CP02
CI 46771047837 compiled the proof-only layer GateASound/GateANegative and unchanged declarative layer. Expanded mutation harness checks exact text, coordinates, cardinality, rights and lease; algorithm-side mutation rebuilds GateARefl before checking GateASound. No mutation result yet established.
