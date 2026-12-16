# autoform

**Executable Lean 4 models of real code, checked against the real runtime, with every
gap named.** A Python command and library over a Lean core: point it at a repository
and it translates the source into a formal interpreter's input, runs the project's own
test suite against the model, proves what it observed in the Lean kernel, attacks its
own proofs with mutants, and writes an evidence directory whose every claim is bound to
the artifacts that support it.

Autoform does not formalize *programs*; it formalizes the *language*. The program
becomes data (`Autoform.Core.Program`), and every property is a theorem about `eval`
applied to that data. Anything the translation cannot model faithfully is a named hole,
never a guess, and the hole counts are the coverage metric. There is no `sorry`, no
`native_decide` and no added axiom anywhere in the trusted path; a gate checks that on
every build.

Open-source (Apache-2.0 for original code; bundled third-party material keeps
[its own notices](THIRD_PARTY.md)) with paid engineering support
([scope](SUPPORT.md)). The package is an alpha: it does not warrant the correctness of
arbitrary software, and its reports say so. See [release acceptance](docs/releasing.md).

## Install

Python 3.10+ on macOS or Linux. Autoform also needs Git, Lean via `elan`, Joern (which
needs a JDK 17+), and the runtime of each source language you want compared (CPython, `cc`,
Java, Go, Node, Kotlin). `autoform doctor` names every missing one and how to install it.

```sh
git clone https://github.com/mbhatt1/autoform && cd autoform
python -m pip install '.[machine]'      # omit [machine] for source code only
autoform setup                          # installs Lean, Joern and, if you have none, a JDK
autoform doctor                         # every required tool present and matching its pin
autoform demo                           # translate and check the bundled C example
```

`autoform setup` downloads only from one place (a GitHub Release named in `toolchains.json`),
checks every file against a pinned SHA-256, needs no `sudo`, and edits no shell profile.
There is also a one-line installer that needs only `curl` and `tar`. See
[docs/install.md](docs/install.md); how the Release is built is in [docs/mirror.md](docs/mirror.md).
`scripts/bootstrap.sh` remains the route for a developer who wants a fresh clone taken
through the full CI closure and audit.

autoform is not on PyPI yet: install from a checkout as above. `v0.0.1` is tagged and has
a GitHub release, but the package has not been published, so `pip install autoform-lean`
does not work yet. What stands between this tree and a cut is in
[docs/release-readiness.md](docs/release-readiness.md) and [docs/releasing.md](docs/releasing.md).

The distribution is `autoform-lean`; the command and import name are `autoform`. Pip
installs the Python package with a bundled runtime (the Lean library, the Joern exporter,
the oracle scripts); the heavy toolchains run in a **workspace** (`--workspace`, default
`.autoform-work`) that holds the build cache and evidence, so installed files stay
read-only. [Packaging and CI releases](docs/packaging.md).

## Sixty seconds

```sh
autoform https://github.com/tkem/cachetools.git Cachetools --ref v7.1.7 --subdir src
```

A Git URL alone is the full assurance workflow: clone at `--ref`, inventory the
repository, translate every supported language, compare the model with the real runtime
on the repository's own tests, prove the observations, run the mutation gate, audit the
axioms, replay the proofs in a fresh kernel, and write
`.autoform-work/artifacts/pipeline/Cachetools/guarantee.json`. Exit `0` means every
required check passed; `1` means the workflow finished with named gaps (the usual outcome
on a real repository — read `run.json` and `guarantee.json` together); `2` means it could
not run.

```sh
autoform --workspace ./proofs source  /path/to/src MyProject     # translate, compare, prove
autoform --workspace ./proofs assure  /path/to/src MyProject     # ...plus gate, audit, assurance case
autoform --workspace ./proofs regress /path/to/repo MyProject --base v1.2.0 --head main
autoform --workspace ./proofs regress /path/to/repo MyProject --base v1.2.0 --machine --files lib/lcm.c lib/gcd.c
autoform --workspace ./proofs pr      /path/to/repo --base v1.2.0 --sarif pr.sarif --markdown pr.md   # evidence level per changed function
autoform --workspace ./proofs machine /path/to/binary MyBinary
autoform formalize MyProject            # infer and judge candidate claims, verify in the kernel
autoform autoformalize /path/to/src     # code -> English -> Lean statements -> kernel proofs
```

Every subcommand, flag, artifact, environment variable and exit code:
[**docs/cli.md**](docs/cli.md). Using it from Python, and reading the artifacts:
[**docs/library.md**](docs/library.md).

![One command, nine entry points](docs/diagrams/01-cli.svg)

## What a run produces

`artifacts/pipeline/<Module>/` holds one JSON artifact per oracle, each a different kind
of evidence about the same model:

| artifact | says |
|---|---|
| `conformance.json` | every call the real runtime made into a translated function, replayed in Lean: **agree / diverge / inconclusive**, with the hole that stopped each inconclusive case |
| `ledger-<Module>.json` | static coverage: holes by cause, hole-free functions, the **verifiable core** (hole-free *and* every callee resolves in the program) |
| `specs.json`, `Autoform/SpecsGen/<Module>.lean` | the observations as kernel-checked theorems, open obligations stated as data, subjects excluded by name and why |
| `mutation.json` | whether the theorems notice changes to their subject — on-subject scores, every survivor listed |
| `audit.json` | axiom sweep, escape-hatch sweep, `leanchecker --fresh` replay, artifact snapshot |
| `guarantee.json` | the claims actually established, each bound to artifact hashes; `verified_scoped` or `unverified` with the failed checks named |

A claim is about the recorded inputs it names unless its theorem is universally
quantified; a scoped certificate can coexist with an assurance case that still has gaps.
![What assure.py actually runs, and what blocks what](docs/diagrams/06-assure.svg)

![Finishing: a green run needs every stage and a verified guarantee](docs/diagrams/07-finish.svg)

Supply your own properties in `autoform.properties.json` and the run proves, gates and
replays them too ([security properties](docs/security.md)).

## How it works

```
source ──joern-parse──▶ CPG ──export_ast.sc──▶ neutral JSON AST ──render_lean.py──▶ Autoform.Generated.<M>
                                                        │                                  │ lake build
   repository's own tests ──sys.settrace──▶ recorded calls ──differential.py──▶ conformance.json
                                                                                           │
             ledger.lean ──▶ ledger.json      synth_specs.py ──▶ SpecsGen/<M>.lean ──▶ mutate.py ──▶ audit_all.py ──▶ guarantee.json
```

![Source → Lean model, and the oracle that checks it](docs/diagrams/02-front.svg)

1. **Parse** — [Joern](https://github.com/joernio/joern) builds a code property graph. The frontend is pinned (`joern-version`); the neutral AST is a function of it.
2. **Export** — `cartographer/export_ast.sc` lowers the CPG into one language-neutral AST. An embedded Python sidecar (`ast`, `symtable`) answers what a CPG gets wrong about Python: scopes, signatures, class bodies, imports, bare annotations. What cannot be modelled faithfully becomes `Stmt.hole "<label>"`.
3. **Render** — `render_lean.py` prints the AST as a Lean term, deterministically; a model over 1000 functions is split into part modules Lean elaborates in parallel (`--shard-functions`).
4. **Type-check** — the model is a `Program` for the fuel-indexed, total interpreter in `Autoform/Lang/Core/Semantics.lean` (dialect-parameterized: Python, C-like, JavaScript, Java, Go).
5. **Conformance** — `scripts/differential.py` traces the project's own test suite, snapshots each receiver into a Lean heap literal, replays the call, and compares. "Not compared" is never "passed".
6. **Ledger** — `Autoform/Ledger.lean` counts holes by cause and computes the verifiable core.
7. **Specs** — `scripts/synth_specs.py` turns observations into `conform_*` theorems proved by kernel computation, mines algebraic laws and fuzzes them before emitting; each candidate is probed alone under a time/memory budget and excluded *by name* if it blows up.
8. **Gate** — `scripts/mutate.py` perturbs the generated program and rebuilds the specs; a theorem that notices no mutant of its subject is reported vacuous.
9. **Audit and guarantee** — `scripts/audit_all.py --strict` (axioms, escape hatches, fresh kernel replay), the SACM assurance case, `guarantee.json`.

A separate path formalizes **machine code**: binaries and assembly are lifted through
Ghidra's SLEIGH into raw p-code with fixed-width Lean semantics, for concrete
kernel-checked assertions and for `regress --machine`, which finds inputs on which two
commits' compiled functions differ and proves the divergence
([machine-code](docs/machine-code.md)). [Architecture](docs/architecture.md) describes
every module; [the trust model](docs/trust-model.md) says what is claimed and on what
basis.

The figures in this section and the next are part of a set of 24 diagrams in
[docs/diagrams](docs/diagrams); the rest are [below](#diagrams).

**Figure 8. Where trust sits**

![Where trust sits](docs/diagrams/08-trust.svg)

## Scale

Peak memory used to grow with the generated module (about 300 MB of resident memory per
MB of Lean). Sharded rendering fixes that: Django's `django/` package — 10,658 functions
after lowering — builds in **244 s at 3.3 GB** peak against **459 s at 16.7 GB** as one
module, and the sharded `program` is kernel-equal to the unsharded one by `rfl`.
Measured 2026-10-09; the commands are in [docs/scale.md](docs/scale.md), which also
records where the pipeline breaks next and in what order.

## Fidelity, measured

![Conformance has three outcomes, and only one counts as evidence](docs/diagrams/04-conformance.svg)

![Three coverage numbers, because one would mislead](docs/diagrams/05-ledger.svg)


The reference corpus is `cachetools` v7.1.7, re-landed on the current exporter on
2026-10-09. Where a row says so, its figure is read from a run artifact by
`scripts/check_docs.py`, which fails when a document and an artifact disagree. Those
artifacts (`conformance.json`, `ledger-<M>.json`) are gitignored build products, so on a
fresh clone `check_docs.py` reports them missing until a pipeline run has produced them.
Rows that no check binds are marked unbound.

| link | oracle | status |
|---|---|---|
| semantics matches the real runtime | differential testing vs CPython / `cc` | `conformance.json`: **94 agree, 0 divergences, 133 INCONCLUSIVE** on 227 cases of `cachetools` v7.1.7 re-landed 2026-10-09 (the September artifact compared 245: it carried no class metadata and so could not refuse the test suite's own `TTLCache` subclasses; see `docs/integrity.md`). **This figure is unbound and not reproducible from the tree:** `conformance.json` is gitignored and no `check_docs.py` row binds the counts. Coverage, not agreement, is the limit; `docs/conformance-coverage.md` ranks the causes of inconclusive cases from the closest checked-in run, and `scripts/conformance_coverage.py` reports the shares and can gate on them. Re-measure with `scripts/differential.py ast-Cachetools.json <src> Cachetools --tests <tests>` |
| the model translates the corpus | ledger | **204 of 209** functions hole-free, **150** in the verifiable core (`ledger-Cachetools.json`; `scripts/ledger.lean.tmpl`) |
| specifications constrain behaviour | source-level mutation gate | **104 of 109 (95.4%)** theorem-mutant kills on `Autoform/Generated/Cachetools.lean` (60 mutants, 0 invalid, 0 inconclusive; seed 20260819; re-run 2026-10-11 after the batched Core change -- Java strings, boxed `dict()`, C `for (;;)`, `MutableMapping.popitem` -- with the same figure as the 2026-10-10 run). **This figure is unbound and not reproducible from the tree:** the run product it was read from was a scratch file that no longer exists, no `check_docs.py` row binds it, and the tracked `mutation-SpecsGenCachetools.json` is not that run -- it records `status: BASELINE_FAILED` (the module under test did not build before any mutation was applied, so it carries no verdict at all). Re-measure with `scripts/mutate.py Autoform/Generated/Cachetools.lean Autoform.Generated.Cachetools --spec-file Autoform/Specs/CachetoolsSpec.lean --spec-module Autoform.Specs.CachetoolsSpec` before quoting it. The unlink theorems `TTLLink_unlink_mrefines` and `TTLLink_unlink_ring` are stated on `applyFunc` of the generated function and score 14 of 14 each, as does the pin `TTLLink_unlink_body`; before that restatement they scored 0 of 14 because they reached the body only through the pin. The 5 surviving mutants (docstring deletions, one equivalent return) and 2 untested theorems are analysed in `Autoform/Specs/CachetoolsSpec.lean` §4 (that section still quotes the earlier run); **24/27** on `Autoform/Lang/Imp/*` with per-theorem attribution (`mutation-Imp.json`) |
| proofs depend on no unsound axiom | axiom sweep over every declaration | clean — `propext`, `Quot.sound`, `Classical.choice` only (`scripts/audit_all.py --strict`) |
| `.olean`s match a kernel replay | `leanchecker --fresh` | VERIFIED |
| untranslated code is declared | hole counting + SACM assumptions | 5 holes, all named |
| every AST names the exporter that made it | `scripts/check_provenance.py` | the four Python corpora carry full provenance (`provenance/*.prov.json`, `exporter_sources` pinned) |

Three figures are reported because one would mislead: **hole-free** is an upper bound;
**call-closed** additionally requires every callee to resolve in the program and is the
verifiable core; **dynamic-hole risk** counts constructs that can still hole on some
input. The other re-landed corpora (`ledger-<M>.json`, `Autoform/SpecsGen/<M>.lean`):
requests 2.32.5 — 226/260 hole-free, core 134, 180 agree / 0 diverge, 35 specs, 0 over the proof budget;
click 8.2.1 — 475/549, core 264, 210 / 0, 73 specs, 0 over the proof budget;
jinja2 3.1.6 — 662/817, core 439, 209 / 0, 68 specs, 0 over the proof budget.

The core counts only calls closed by *translation* (`closedByTranslation`, the same
number as `verifiableCore`); a hole-free function whose open callees are all contracted
standard-library calls is counted separately as `closedByContract` and never added to the
core — on the ledgers on disk that is cachetools 0, requests 1, click 5, jinja2 2
(`closedByContract` in each `ledger-<M>.json`, bound by `scripts/check_docs.py`;
`scripts/ledger_corpus.sh <src> <M>` regenerates a ledger; the two numbers are defined in
[docs/ledger-schema.md](docs/ledger-schema.md)).

## Languages

| | translates | differential oracle | notes |
|---|---|---|---|
| Python | yes | CPython | the reference dialect: objects, closures, exceptions, generators, boxed containers, calling conventions, properties, class hierarchies with [external base contracts](docs/contracts.md) |
| C / C++ | yes | `cc` / `clang`, including Linux kernel units through a declaration shim | typed fixed-width numerics; UB is a hole, never a number |
| Java, Kotlin | yes | JVM | |
| Go | yes | `go` | |
| JavaScript, TypeScript | yes | Node | |
| machine code | SLEIGH p-code | native execution where the host can | ELF, PE, Mach-O, raw bytes, `.s` via clang |

Evaluating autoform for a team? [docs/adoption.md](docs/adoption.md) is the brief for an
engineering manager or security reviewer (what it proves and does not, language coverage,
security posture, integration, a first-week plan); the pull-request check is
[docs/github-action.md](docs/github-action.md).

Per-language coverage, with what each front end does and does not provide, is in
[docs/languages.md](docs/languages.md). Whole-repository formalization is not the goal:
the output is a verified core plus declared assumptions for everything else, and
[the goal statement](docs/GOAL-arbitrary-codebases.md) sets the bar as milestones with
named exit criteria.

## Design commitments

- **Nothing is silently dropped.** Untranslated constructs are holes tagged with the
  construct that produced them; the ledger counts them and the assurance case names each.
- **Ignorance ≠ behaviour.** `outOfFuel` (did not run long enough), `hole` (did not
  translate) and a value are three outcomes, never collapsed.
- **Only the kernel sets a status.** Judges rank, agents propose, oracles compare; a
  theorem is proved when Lean says so and audited when `leanchecker` replays it.
- **Total semantics.** Structurally recursive on fuel; no `partial`, no `sorry`.
- **A number nobody can reproduce by a named command is not a result.** Documents name
  the command; `check_docs.py` keeps the quoted figures equal to the artifacts.

## Findings the tooling produced

Each was found by an oracle, not designed in; the design record (`STRATEGY.md`) has the
full account.

- **Dialect arithmetic.** The first differential run found `fmod(6, -9)`: CPython −3,
  Lean 6. Python floors, C truncates. The semantics became dialect-parameterized.
- **A stale `.olean` made the oracle lie** — ten fictitious divergences from the previous
  semantics. Oracles now fingerprint the artifacts they read and re-run if they moved.
- **A live mutant was reported as a divergence.** The oracle now refuses a module with a
  `.mutate-backup` sentinel.
- **A `@property` read computed `unit`, silently.** The read now holes, which *raised*
  the hole count by 18; a metric that falls when a wrong answer is corrected measures the
  wrong thing.
- **A bare annotation was an attribute read.** `self.name: str` raised `AttributeError`
  in the model (click's `Parameter.__init__`); Language Reference §7.2.2 evaluates the
  target's sub-expressions and never its final access.
- **A bare call resolved to a method.** `set()` beside jinja2's only `….set`,
  `_MemcachedClient.set` — eight divergences, one resolution rule (`Ctx.resolveCall`).
- **Class metadata made the model honest and empty at once.** Recording hierarchies let
  the oracle refuse receivers it could not model; `class Cache(MutableMapping)` then
  compared 40 calls instead of 245. External base-class contracts, verified against the
  live class, brought it back to 94 with every inconclusive case named.
- **One theorem held 63 GB.** A click spec module sat in swap for 90 minutes; 47 of its 59
  theorems prove alone in seconds. Candidates are now probed alone under a budget.
- **41% of the FVSpec benchmark is vacuous under static screening** — 3,833 of 9,352
  problems, mostly determinism tests that purity makes `rfl`.
- **The mutation gate's "100%" was an artifact of the gate.** Its diagnostic regex never
  matched this toolchain, so every kill came from a coarse fallback. Attribution is now
  per theorem and the fallback is gone.

## Not yet built

The four gaps that stood for most of the project's life, each stated as a measurement
rather than an impression:

* **Mutable containers — done.** A Python list or dict literal allocates; containers have
  identity; `a = [1,2]; b = a; b[0] = 9` makes `a[0]` nine, as in CPython
  ([the migration](docs/boxed-containers.md)).
* **Cross-scope writes — done** where the binding dominates the capture. `nonlocal` is
  boxed in the defining scope and shared with the closure; anything else still holes
  ([§11](docs/languages.md)).
* **Calling conventions — done.** Literal, in-program-function, module-attribute and
  class-attribute-sentinel defaults bind; `@staticmethod`, `@classmethod` and `@property`
  definitions and recovered signatures translate; a receiver followed by only
  `*args, **kwargs` binds; a callee that is a run-time value is called
  (`Expr.callValue`). Every calling shape `cachetools` uses translates.
* **Language-specific numeric behavior — no open divergence.** The differential suite
  runs across the whole language matrix against real runtimes: 5 passed, 2 xfailed,
  neither xfail numeric ([typed numerics](docs/typed-numerics.md)).

What remains is listed per language in [docs/languages.md](docs/languages.md) and for
machine code in [docs/machine-code.md](docs/machine-code.md); the bar is
[the goal statement](docs/GOAL-arbitrary-codebases.md). Generator expressions that are
stored or returned, `async`/`await`, decorators the exporter cannot apply
(`functools.total_ordering`), and stdlib classes beyond the contracted ABCs are the open
Python items; each is a counted hole label, not a silent approximation.

**The remaining cachetools holes, measured.** The table is a snapshot to re-measure, not
a current figure: passes close labels concurrently, and a count in prose is stale the
day it is written. Reproduce it before quoting it:

```sh
./autoform.sh /path/to/src Cachetools                  # stage 3 leaves ast-Cachetools.json
python3 scripts/lang_matrix.py ast-Cachetools.json     # holes by cause, per corpus
```

| label | holes | what it is |
|---|---|---|
| `class-construction:unresolved-lexical-identity` | 5 | `collections.OrderedDict()` and `weakref.WeakKeyDictionary()` in the cache constructors: the exporter declines to allocate an instance of a class it cannot identify, where it used to hand back an opaque object. A contract for those two classes, like the external base-class contracts in [docs/contracts.md](docs/contracts.md), would close it. |

On 2026-10-09 that is 5 holes across 5 of 209 functions; on 2026-09-21 it was 3 across
2, down from 134 across 111 at the start of the pass that closed them.

## Diagrams

Drawn from the code, one per subsystem. Each is a standalone SVG in [`docs/diagrams`](docs/diagrams) and legible on a light or dark page. Figures 1, 2, 4, 5, 6, 7 and 8 appear above; the rest are here.

<details>
<summary>The other 17 figures</summary>

### 3. The program becomes data; gaps become named holes

![The program becomes data; gaps become named holes](docs/diagrams/03-data.svg)

The translator never guesses. Anything it cannot model becomes `Stmt.hole "<label>"`, the ledger counts holes by cause, and that count is the coverage metric. Theorems are checked by the Lean kernel, then swept for added axioms.

<sub>Code: README intro; `Autoform/Lang/Core/Semantics.lean`; `Autoform/Ledger.lean`</sub>

### 9. The formalize harness: propose, verify, repair, reverify

![The formalize harness: propose, verify, repair, reverify](docs/diagrams/09-harness.svg)

Used by `autoform formalize`. Judges choose what to try and how to read a witness; the verifier alone assigns a status.

<sub>Code: `src/autoform/harness/pipeline.py` (docstring, `HELD`, `MODEL_STATUSES`)</sub>

### 10. autoformalize: code → English → Lean → kernel

![autoformalize: code → English → Lean → kernel](docs/diagrams/10-nl.svg)

Every stage reads and writes JSON in one run directory. A failing stage is recorded and later stages run on whatever exists; a stage with missing inputs is `blocked`, and the report is always written.

<sub>Code: `src/autoform/nl/pipeline.py` docstring; `nl/schema.py`</sub>

### 11. The mutation gate: break the model, see who notices

![The mutation gate: break the model, see who notices](docs/diagrams/11-mutate.svg)

A theorem that notices no mutant of its subject is VACUOUS. With a subject map the score counts only mutants of that theorem’s own declarations (on-subject); without it, all mutants count.

<sub>Code: `scripts/mutate.py` L189-440 (operators), L1053 (baseline), L1156-1215 (classify), L1259-1295 (score)</sub>

### 12. Spec synthesis: from observations to kernel-checked theorems

![Spec synthesis: from observations to kernel-checked theorems](docs/diagrams/12-synth.svg)

Candidates that cannot be proved are not dropped silently: they become `OpenObligation` records named `stmt_<id>`, and candidates that blow the budget are excluded by name in `budgetExcluded`.

<sub>Code: `scripts/synth_specs.py` `main()` L2099-2665; `gen_candidates` L747; `refute` L964; `budget_probe` L1769; `compile_repair` L1980</sub>

### 13. audit_all --strict: what can fail a proof

![audit_all --strict: what can fail a proof](docs/diagrams/13-audit.svg)

Freshness is a content-hash snapshot (`proof_artifacts.py`), not a timestamp comparison. The agent that read the code found that the `--strict` help text says demonstration `sorry` findings fail, but no code path does that.

<sub>Code: `scripts/audit_all.py` L231-243, L339-396, L114, L441, L559-591</sub>

### 14. guarantee.json: every check must pass or there are no claims

![guarantee.json: every check must pass or there are no claims](docs/diagrams/14-guarantee.svg)

Claims are emitted only when the failure list is empty. A claim names its theorem, subject and recorded case count, and the file carries a map of artifact digests (`evidence_sha256`); `sacm.py` does not read `guarantee.json`.

<sub>Code: `scripts/guarantee.py` `emit()` L49-215 (checks L55-153, claims L165-171)</sub>

### 15. The assurance case: five goals under one claim

![The assurance case: five goals under one claim](docs/diagrams/15-sacm.svg)

`sacm.py` writes `sacm-<M>.json` (an in-toto envelope with sha256 subjects) and exits 0 only if G1 is SUPPORTED. Dashed boxes are sub-goals; defeaters D1, D2, D3 and D3.1 attach to G2 and G3.

<sub>Code: `scripts/sacm.py` `build_case` L274; goals L318-995; `weakest()` L108; `coverage_cap` L88</sub>

### 16. Exporter: Joern graph → neutral AST → Lean term

![Exporter: Joern graph → neutral AST → Lean term](docs/diagrams/16-export.svg)

Lowering of generators and Python truth contexts happens in the renderer, not the exporter. The exporter’s own job is the AST plus whatever the Python sidecar knows about scopes, signatures, try blocks and exceptions.

<sub>Code: `cartographer/run.sh`, `export_ast.sc` L26-29, `compiler/SourceCompiler.scala` L15051 (run), L1264 (sidecar), `render_lean.py` L645-648</sub>

### 17. The Core language, as the Lean kernel sees it

![The Core language, as the Lean kernel sees it](docs/diagrams/17-core.svg)

Constructor counts and names are read from the inductive types. A call frame is an association list; heap objects carry a class, fields, captured variables, an optional payload and a version.

<sub>Code: `Autoform/Lang/Core/Syntax.lean` L54, L212, L359, L426, L452, L632, L790, L828; `Semantics.lean` L89, L2550, L3449, L3569; `Numeric.lean` L194</sub>

### 18. regress and pr: two ways to ask “did this change matter?”

![regress and pr: two ways to ask “did this change matter?”](docs/diagrams/18-regress.svg)

`regress` runs the whole pipeline at both refs and diffs the reports. `pr` only analyses functions that changed, and reports the highest level of evidence reached for each; behaviour is tracked separately (changed, unchanged-on-inputs, not-compared).

<sub>Code: `src/autoform/cli.py` L877-980; `scripts/regression.py` L161-317; `scripts/pr_mode.py` L158 (levels), L415, L1017, L2322, L2616</sub>

### 19. Machine code: binary → p-code → Lean, and diverging inputs proved in the kernel

![Machine code: binary → p-code → Lean, and diverging inputs proved in the kernel](docs/diagrams/19-machine.svg)

The Lean side of the machine path lives in `Autoform/Lang/PCode`; values are naturals reduced modulo 2^8·size, and each concrete assertion is a `theorem checked_i … := by rfl`.

<sub>Code: `scripts/formalize_machine.py` L49-424; `binary_loader.py` L40-204; `machine_regress.py` L96-664; `Autoform/Lang/PCode/Semantics.lean`</sub>

### 20. Workspace, caches and the eight stages of autoform.sh

![Workspace, caches and the eight stages of autoform.sh](docs/diagrams/20-workspace.svg)

An existing workspace is accepted only if its manifest matches and every packaged file still has its recorded hash. The agent that read the code did not verify that the CLI workspace and the cache’s `.autoform-work` resolve to the same directory when run from an `init`’d workspace.

<sub>Code: `src/autoform/cli.py` L33-152, L1266-1286; `scripts/work_cache.py`; `oracle_cache.py` L310; `autoform.sh` L188-301</sub>

### 21. Guard rails added around the codebase

![Guard rails added around the codebase](docs/diagrams/21-guards.svg)

All but the provenance row are new in this PR; highlighted rows are the ones that run automatically. `Autoform.NLModel.TestFixturePython` is test-only by design and is listed, with its reason, in `scripts/wiring_allowlist.txt`, so `check_wiring.py` exits 0 on the real tree. `CharLiteralSpec` and `VariadicSpec` are now imported by `Autoform.lean` and `Autoform/CI.lean`, so they are built and audited.

<sub>Code: `scripts/check_wiring.py`; `check_cli_docs.py`; `conformance_coverage.py`; `tcb_size.py`; `docs/trusted-base.md`</sub>

### 22. Sandbox coverage: what is confined now

![Sandbox coverage: what is confined now](docs/diagrams/22-sandbox.svg)

Only macOS seatbelt was exercised. bwrap and unshare paths were checked by reading `sandbox.py`, and the wasm compile steps never ran because no wasm-capable clang is installed. `RLIMIT_AS` is not reliably enforced on macOS, and a low `RLIMIT_NPROC` counts all of the user’s processes.

<sub>Code: `scripts/sandbox.py` `limits()`, `_limit_prefix()`; `native_c.py` `_compile_run()`; `wasm_backend.py` `WasmCaller.run`</sub>

### 23. guarantee.json and the assurance case now check each other

![guarantee.json and the assurance case now check each other](docs/diagrams/23-crosscheck.svg)

Before this, `sacm.py` never read `guarantee.json`, so the two could disagree silently. Tests use synthetic files; no real Lean-produced `guarantee.json` was run through it.

<sub>Code: `scripts/sacm.py` `guarantee_disagreement()`; `tests/test_guarantee_sacm_consistency.py`</sub>

### 24. The tidy workflow, and what it refuses to touch

![The tidy workflow, and what it refuses to touch](docs/diagrams/24-tidy.svg)

Applied once to this tree it rewrote 172 Python files under `src/` and `tests/`; 8 files stay unformatted because formatting them would change the syntax tree. The workflow itself has not yet run on GitHub.

<sub>Code: `scripts/tidy.py`; `.github/workflows/tidy.yml`; `tests/test_tidy.py`</sub>

</details>

## Documentation

[docs/README.md](docs/README.md) is the index. Start with
[cli.md](docs/cli.md), [library.md](docs/library.md) and
[architecture.md](docs/architecture.md); [running.md](docs/running.md) covers the
checkout entry points (`./autoform.sh`, `./assure.sh`, `scripts/reland_corpus.sh`) and
troubleshooting; [integrity.md](docs/integrity.md) explains the checks that keep the
program measured equal to the program intended, each named after the incident that
motivated it. [tools.md](docs/tools.md) indexes the helper scripts, including the manual
ones; [trusted-base.md](docs/trusted-base.md) names what the results rest on and what
checks each part. `scripts/check_wiring.py` fails CI when a Lean module or script is
referenced by nothing, and `scripts/tidy.py` (with the Tidy workflow) applies
behaviour-preserving cleanup. [CONTRIBUTING.md](CONTRIBUTING.md) has the working rules.

## Dependencies

Lean 4.30.0-rc1 · [Specimen](https://github.com/strata-org/specimen) ·
[Aesop](https://github.com/leanprover-community/aesop) ·
[Plausible](https://github.com/leanprover-community/plausible) ·
[Joern](https://github.com/joernio/joern) 4.0.606 · Python 3.10+ · the source language's runtime ·
[SemIf (OpenJev)](https://github.com/TheoLeeCJ/SemIf-OpenJev) for `formalize`'s default judge ·
pypcode and friends for `[machine]`.
