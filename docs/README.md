# docs

Reference documentation for autoform. `../README.md` is the overview and `../STRATEGY.md`
is the design record, which carries the reasoning behind everything here.

## Start here

| Document | What it covers |
|---|---|
| [`install.md`](install.md) | One-line install, the installer and `autoform setup`, offline installs, where every download comes from, uninstall and troubleshooting. |
| [`usage.md`](usage.md) | The commands: translate a repository, a directory or a binary; compare two commits; supply security properties; infer properties. |
| [`architecture.md`](architecture.md) | How the pieces fit: the approach, why the CPG is treated as a universal AST, the pipeline stage by stage, and what every module and script is for. Start here. |
| [`trust-model.md`](trust-model.md) | What is claimed and on what basis: the four independent oracles, the G1–G5 assurance goals, the status lattice, and an explicit list of what the system does *not* establish. |

## Guides

| Document | What it covers |
|---|---|
| [`running.md`](running.md) | The entry points, how to read the ledger, running individual oracles, reproducibility and provenance, troubleshooting, and exit codes. Installation is in [install.md](install.md). |
| [`security.md`](security.md) | Security applications, a vulnerability-fix workflow, current proof boundaries and the features needed for security automation. |
| [`autoformalize.md`](autoformalize.md) | `autoform autoformalize`: code → English → Lean statements → bounded and real-runtime checks → kernel proofs, over AI-written validated models (L0) or the deep translation, with the L1 step that proves a model equal to the deep translation. |
| [`harness.md`](harness.md) | `autoform formalize`: candidate claims, the SemIf/OpenJev judge (selection, intent, counterexample classification, repair ranking), Lean-kernel verification, CEGIS, certificates and the formalization diff. |
| [`languages.md`](languages.md) | Per-language support, and what each front end does and does not provide. |
| [`wasm-ir.md`](wasm-ir.md) | The second IR for C: clang → wasm64 → Lean Wasm semantics, as an independent cross-check of the Core path. |
| [`machine-code.md`](machine-code.md) | Binary and assembly formalization, raw p-code semantics, concrete proofs, and remaining coverage gaps. |
| [`scale.md`](scale.md) | How the pipeline behaves on codebases larger than the reference corpus. |
| [`packaging.md`](packaging.md) | Building the Python package, installing a wheel into your own Python, writable workspaces, distribution validation and CI. To install autoform, use [install.md](install.md). |

## Reference

| Document | What it covers |
|---|---|
| [`layout.md`](layout.md) | Which file implements which layer. |
| [`core-language.md`](core-language.md) | Reference for the Core language: every `Val`/`Expr`/`Stmt` constructor, the heap/env/context model, the four evaluation outcomes, dialects, and the hole taxonomy. |
| [`ledger-schema.md`](ledger-schema.md) | The trust ledger as a SACM profile: node vocabulary, evidence types, combination rules. |
| [`contracts.md`](contracts.md) | Boundary contracts for code outside the verified core. |
| [`typed-numerics.md`](typed-numerics.md) | Preserving Joern's integer types through Core, numeric conformance tests, and remaining gaps. |
| [`boxed-containers.md`](boxed-containers.md) | The design for mutable containers — the gap behind `setIndex:immutable-containers`. |
| [`fuel.md`](fuel.md) | The fuel-indexed interpreter: why `outOfFuel` is not divergence, fuel monotonicity across all seven interpreter functions, finalizer state and failure propagation, and generated fuel-independent proofs. |
| [`integrity.md`](integrity.md) | Checking that the program measured is the program intended. Each check is named after the incident that motivated it, including a mutant that survived four commits with every proof passing. |
| [`fvspec.md`](fvspec.md) | The FVSpec benchmark harness and the anti-vacuity screen run across it. |

## Results, findings and goals

| Document | What it covers |
|---|---|
| [`status.md`](status.md) | Measured results, the trust chain, and what is not built yet. Every figure here is bound to an artifact by a test. |
| [`findings.md`](findings.md) | Bugs the tooling found in itself, and what each one changed. |
| [`GOAL-arbitrary-codebases.md`](GOAL-arbitrary-codebases.md) | The bar for "works on arbitrary codebases", as eight milestones with named exit criteria — a goal statement, not a status report. |

## Maintaining the project

| Document | What it covers |
|---|---|
| [`mirror.md`](mirror.md) | How the toolchain mirror works, how to publish it, and how to bump a pinned version. |
| [`../CONTRIBUTING.md`](../CONTRIBUTING.md) | The project's working rules. Read them before submitting anything. |

**Standing caveat.** Coverage figures, hole counts and claim statuses move with every
change to the exporter, the semantics or the modelled stdlib. Documents here name the
command that regenerates a figure rather than quoting it. Where a snapshot is unavoidable
it is labelled with a date and a commit. If a document and an artefact disagree, the
artefact wins and the document is a bug.
