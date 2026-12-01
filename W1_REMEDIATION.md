# W1 remediation — candidate, verification pending
Baseline c02d4b50f0240673d6e7958985689a06732eca62; review PR 12 at 8531ea9f2e62acc519ae2b8212b1d6434f206546. Reviewer CI 46583807916 was inspected: 30 modules, 24 examples, 3 symbolic results, 44 closed context outputs, two expected mutants. The reviewer correctly distinguishes machine truth from model adequacy.

| ID | Candidate treatment | Status before CI and control review |
|---|---|---|
| W1-S1-01 | Typed Pat, width-specific checks, symbolic selection, candidate spec | PARTIALLY RESOLVED — candidate not verified/accepted |
| W1-S1-02 | EvalResult, full iff and four corollaries, proof-level reason mutant | PARTIALLY RESOLVED — candidate not verified |
| W1-S1-03 | Document numerical representation/refinement; no migration | RESOLVED as scoped documentation, performance work deferred |

## Representation engineering (S1-03)
Rocq nat is an inductive Peano representation; its symbolic theorems are valid even at 256-bit mathematical values, but naïve unary evaluation requires magnitude-proportional constructors. Binary N uses N0/Npos positive, and positive is a binary representation of strictly positive integers (zero requires a separate constructor); value size is logarithmic in magnitude. A binary representation is preferable for computational extraction of arbitrary-width values; fixed-length big-endian bytes are preferable at the Rust/codec boundary (e.g. [u8;32] for a SHA-256 schema), with lexicographic unsigned-byte order matching numeric order at equal lengths. Use a schema-dependent width for the general model; no hard-coded 32-byte assumption in mathematical W1. Scalar counters and times may use checked u64 only at the implementation boundary. No benchmarks are claimed. No conversion of a concrete 2^64 unary nat is attempted; symbolic proofs avoid it.

Future refinement obligations: define encode/decode relations between nat, N and byte vectors on precisely bounded carriers; prove round-trip both directions, injectivity, equality/order reflection, width and overflow checks (including sum iss+ttl), canonical fixed-width encoding, correct rejection of malformed/noncanonical bytes, constructor disjointness for each ID type, no cross-domain coercion, membership and filter correspondence for patterns, preservation of Rev*, matches, eval full reason, Fresh, Chg, lease/leaseQ and WF; model resource exhaustion and allocation/checked arithmetic independently of mathematical totality. Rust typed wrappers should prevent mixing RevId/ProvId/Lang etc. Verify against actual Rust using refinement or explicitly label differential tests as tests only. Benchmark production-size digests in a separate spike. Do not change W0 nat or claim extraction/refinement success now.

## Reproduction
Use pinned image rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba with checkout of exact candidate SHA. Run:
```bash
docker run --rm -v "$PWD:/source:ro" --entrypoint bash rocq/rocq-prover@sha256:9a1e969649a3cc3c6f310d5be5a842e2187384560337c6c0807aba9f8565efba -c 'eval "$(opam env)"; bash /source/verification/evidence-agent/reviews/w1-remediation/reproduce.sh /source'
```
Original IndependentW1.v is archived byte-identically under reviews/w1-r4, and 24 scenarios adapted to typed contract under reviews/w1-remediation. New symbolic theorems replace (not erase) the old r4 blindness conclusions. CI guard checks frozen blob and accepted W0 .v files. Candidate results pending. No W2/P1/E0b, no merge, no owner approval or freeze.
