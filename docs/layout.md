# Repository layout

Which file implements which layer. For how the pieces fit together see [architecture.md](architecture.md). Moved from the top-level README on 2026-12-15.

| Path | Layer | Role |
|---|---|---|
| `Autoform/Lang/Core/Syntax.lean` | 3 | Universal deep embedding: objects, heap, exceptions, containers, iteration. `Expr.hole`/`Stmt.hole` are the effect boundary. |
| `Autoform/Lang/Core/Semantics.lean` | 2 | Fuel-indexed total interpreter with an explicit heap, method dispatch, exceptions. Dialect-parameterized. No `sorry`, no `partial`. |
| `Autoform/Ledger.lean` | 6 | Coverage, holes-by-cause, verifiable core; JSON evidence for the assurance case. |
| `Autoform/Tactics/Portfolio.lean` | 5 | Tiered proof portfolio; records open obligations instead of admitting them. |
| `scripts/audit_all.py` | 6 | Axiom sweep over every declaration + source sweep for escape hatches. |
| `scripts/mutate.py` | 4 | Mutation gate — tests whether selected changes to the translated subject invalidate its specifications. |
| `scripts/sacm.py` | 6 | SACM assurance case + in-toto attestation. |
| `scripts/fvspec.py` | 4 | Vacuity screen over the FVSpec benchmark. |
| `Autoform/Harness/Audit.lean` | 6 | `#audit_axioms`, `#audit_depends`, `#audit_ledger` — Lean metaprogramming. |
| `Autoform/Harness/Conformance.lean` | 4 | Specimen-derived generators; the refutation gate. |
| `Autoform/Lang/Imp/*` | — | Minimal worked example with a proved `evalStmt_sound`. |
| `cartographer/formalization_graph.sc` | 1 | Joern query: call graph, effects, formalizability score. |
| `cartographer/export_ast.sc` | 3 | CPG → neutral AST. Deterministic; no LLM on this path. |
| `cartographer/render_lean.py` | 3 | Neutral AST → Lean. Infers dialect from file extension. |
| `scripts/differential.py` | 2 | Conformance oracle vs CPython / `cc`. |
| `Demo.lean` | — | Refutation gate, axiom audit, vacuity detection, ledger. |
| `Autoform/Lang/Core/Syntax.lean` — `Payload`, `Val.unbox`, `DefaultValue` | 3 | Boxed containers (`Obj.payload`, `Obj.version`); the view through a box that splatting and indexing read; and the closed two-constructor type of parameter defaults Core can bind without function-object state. |
| `Autoform/Lang/Core/Semantics.lean` — `execForRef`; `Iteration.lean` | 2 | Live list iteration and heap-backed Python iterators. Dictionary value replacement is allowed; size changes raise `RuntimeError`, and unrepresented key-layout changes remain a hole. |
| `Autoform/FuelMono.lean` | 2 | Eight-way simultaneous fuel-monotonicity induction over the interpreter. Every recursive branch needs a clause; a new one announces itself here. |
| `scripts/check_provenance.py` | 6 | Every tracked AST is attributed to a Joern build + exporter hash, or named in `provenance/unattributed.json` with a reason. Required CI gate. |
| `scripts/synth_specs.py` | 4 | Layer-4 specification synthesis from observations; emits `Autoform/SpecsGen/*`. |
