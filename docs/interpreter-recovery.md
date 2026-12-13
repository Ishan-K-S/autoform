# Interpreter recovery

Recovery record of the second interpreter round: preserved worktrees, then each extension with its validation evidence. The completion target remains [the arbitrary-codebase goal](GOAL-arbitrary-codebases.md), including the corpus comparisons, kernel proofs and provenance gates. This is a recovery record, not a completion claim.

**Dated record.** This file was last changed on 2026-09-26 (`git log -1 --format=%cs -- docs/interpreter-recovery.md`); every gate status below is as of that date. Later commits record the gates it reports as failing being green: commit `34bd308` (2026-10-21) rebuilt the tree "with every audit gate green" after the corpus re-lands and provenance re-pins of 2026-10-09 to 2026-10-22. `scripts/check_render.py` and `scripts/check_provenance.py` are the current answer, not this document.

```mermaid
flowchart TD
    D["Decorators<br/>definition-time rebinding"] --> G["Generators<br/>suspended heap frames"]
    G --> IT["Iterators<br/>Core/Iteration.lean"]
    G --> GE["Generator expressions<br/>same frame compiler"]
    GE --> TC["Truth consumers<br/>any / all / sum"]
    TC --> TCond["Truth conditions<br/>if, while, not, and/or"]
    TCond --> SM["Scope metadata<br/>same-line lambdas"]
    SM --> OL["Object lookup<br/>attribute order"]
    OL --> INH["Inheritance + slots<br/>C3 lookup"]
    INH --> NH["Native heap observations"]
    NH --> NS["Module namespaces +<br/>compiler rewrite"]
```

Boxes follow the order of the sections below (order of work, not a dependency claim).

## Starting state

The latest Claude session stopped during its second interpreter round. Inspection on 2026-09-22 found the main checkout at `40c9a8e`, with several uncommitted worktrees, now preserved. Their contents need review and live source tests; earlier successful build messages do not establish semantic fidelity.

| Slice | Existing work under `.claude/worktrees/` | Next work |
|---|---|---|
| Decorators | `agent-a01d6352dbddae745` | Applied at definition time for in-program decorators (languages §16.J): raw bodies are `<name><undecorated>`, source entries are auxiliary forwarding functions, class-body methods bind through stored class attributes, and traced frames compare against the raw body. External decorators remain `decorator:external:*` for Milestone 3. |
| Generators | `agent-a80201a5d8016fae2`, commit `bb6d0f0` | The main checkout now compiles ordinary generator functions to suspended heap frames. The eager consumer substitution from this worktree remains unmerged. Complete the explicit protocol and iterator gaps below. |
| Exception handlers | `agent-a2612eb7fc5911288` | Validate imported names, aliases, shadowing and multiple inheritance against real CPGs and CPython. |
| Expression statements | `agent-accbd26162643b16c` | Recovered and extended in the main checkout; see languages §17.R4 and the source numeric tests. |
| Bytes and related syntax | `agent-a624c48684ae2a813` | Complete the new value representation, proofs, exporter and runtime comparisons. |
| Class hierarchy / JavaScript | `agent-a3a175605a06c962b` | Complete consistent name normalization, hierarchy export/rendering, inherited dispatch and comparisons. |
| Java | `agent-a95ece4fbb2788b31` | Repair failed guards, review constructors/catches/loops, then compare with Java. |
| Go pointers | `agent-a9c28543f59d067ab` | Already merged at `40c9a8e`; composite literals and range still need real frontend shapes. |
| Proof cost | `agent-a64f359a43f9cc15f` | Review unfinished proof refactoring without weakening statements; benchmark kernel computation. |
| Python library models | `agent-a584b9bb999543f40` | No working-tree changes were present; resume from external-callee measurements. |

The expression work also exposed missing boxed-input support for `tuple` and empty-name context-manager calls misclassified as allocations; both have runtime regressions now. Still open: general context-manager exception suppression, generator expressions, function/method name collisions and the other slices.

## Decorators

Fresh CPG in `/tmp/autoform-decorator-recovery/`. Joern emits `target = decorate(2)(decorate(3)(def target(...)))` at the definition, nested definitions included. Core's `callValue` already evaluates the callee before its arguments.

- Prerequisite: the recovered exporter carries statements through computed callees and snapshots them before later argument statements.
- Each decorator expression is read as a value, not a static callee; the raw body is renamed so no static or suffix resolution bypasses the rebound name; `undecoratedOf`/`decoratedEntries` are recorded so the pipeline tells the raw body from the decorated source entry point apart.

## Generators

Needs a resumable interpreter state: Python saves locals, the instruction position and pending exception handling across a yield, and evaluates the leftmost iterable of a generator expression at creation ([generator and yield reference](https://docs.python.org/3/reference/expressions.html#yield-expressions)).

```mermaid
flowchart LR
    J["Joern: yield and return<br/>are both RETURN nodes"] --> E["exporter distinguishes them,<br/>records generator metadata"]
    E --> L["generator_lowering.py<br/>suspension markers to Core ops"]
    L --> H["heap object: locals dict,<br/>instruction position,<br/>lifecycle state, pending exception"]
    H --> M["auxiliary methods:<br/>__iter__, __next__, send"]
```

- `cartographer/generator_lowering.py` compiles the suspension markers to ordinary Core operations (diagram). Creation does not execute the body. Loops, exception handlers and pending `finally` work retain their continuation across suspension, including a yield inside the finalizer itself.
- Protocol methods are shared across frames; only the resume body is specific to a source function. Straight-line statement chains are lowered iteratively. Excessively large or nested control graphs retain named resource-limit holes.
- Regression source `examples/python_control/generators.py`, exercised by `tests/test_source_generators.py`: the opt-in test parses it with Joern, compares Core execution with CPython, then proves the results by kernel computation. Run with `AUTOFORM_TEST_JOERN=1 JOERN_HOME=<joern-cli-directory> pytest tests/test_source_generators.py -q` with `lake` on PATH.
- Remaining gaps are explicit: `generator:yieldFromS`, `generator:close`, `generator:throw`, `generator:return-value`, `generator:free-variable-cells`, `generator:closure-frame` and `generator:async`. Return values need exception payloads; free variables need shared cells.
- A lowering of statement-position `yield from` was written and withdrawn on 2026-11-13: it changes the render of every corpus with a `yield from`, so it must land together with those re-renders, ledgers and spec modules (`docs/core-language.md`, `generator:yieldFromS` row).

Design constraint: keep execution structurally recursive on explicit fuel. Per Lean's [recursion reference](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/), `partial` definitions are opaque to kernel reduction and well-founded recursion may add kernel reduction cost. A continuation datatype with a fuel-bounded step function fits the existing trusted interpreter and its computation proofs, so the frame compiler reuses that interpreter rather than introducing host-language coroutines or opaque execution. Generated-expression factories remain auxiliary functions, with source bodies visible in coverage analysis.

Validation (2026-09-22) passed: source comparison and kernel proofs, long-body lowering regression, `lake build`, full Python suite, render round-trip tests, strict `Autoform.Runtime` audit with fresh kernel replay. Tracked renders remain byte-identical. A repository-wide fresh kernel audit is a separate gate and must finish before being reported as passed. The full audit started before the iterator work ended with verdict `FAIL`: it correctly detected that source and compiled artifacts changed during the run. It cannot establish the current tree's integrity; the replacement run must use a stable build.

## Iterators

Suspended `for` uses the `iter`/`next` protocol. `Autoform/Lang/Core/Iteration.lean` now provides:

- heap-backed list, tuple, string and dictionary iterators;
- sequence fallback through `__getitem__`;
- callable/sentinel iteration.

Behavior:

- Positions and exhaustion survive across calls; list mutations remain visible. Dictionary value replacement is allowed, size errors remain sticky, and same-size key-layout changes retain `iterator:dict-keys-changed` because Core does not represent CPython's dictionary slots.
- An `__iter__` method that returns a list now raises `TypeError`, as Python requires an iterator result.
- Synthetic loops retain their own iterator references; nested dictionary, iterator and sequence-protocol loops cannot overwrite an enclosing loop's hidden state.
- The synthetic protocol methods execute through ordinary Core calls without entering the source function table.
- Callable/sentinel iteration follows CPython's [iterator implementation](https://github.com/python/cpython/blob/3.14/Objects/iterobject.c): compare sentinel first, skip equality for identical objects, and preserve exhaustion if a callback re-enters the iterator.
- Gaps: unknown identity that can affect equality retains `iterator:sentinel-identity`; unknown custom exception ancestry retains `iterator:exception-hierarchy`. Runtime frame fields are not exposed by the pure `getattr`/`hasattr` models.
- Tests: `tests/test_source_iterators.py` using `examples/python_control/iterators.py`.

Bound-method callbacks:

- An ordinary bound method passed as a callback now preserves its receiver. Joern type-recovery reference nodes appended beside real arguments are excluded by the exporter (source expression and effects kept).
- Source methods read from instances become callables with the receiver captured, per Python's [instance-method rules](https://docs.python.org/3/reference/datamodel.html#instance-methods).
- Taking a builtin iterator's synthetic method as a value remains the explicit `field:runtime-method` gap; calling that method directly is supported.

Validation (2026-09-22) passed: source-to-CPython comparisons and kernel proofs, nested-loop kernel regression, full Python suite, `lake build`, strict `Autoform.Runtime` audit (stable source and compiled artifacts throughout fresh kernel replay), docs and spec freshness checks; tracked renders stayed byte-identical. The full strict audit then passed on an independent frozen copy of commit `bbe15f03c0e9596ff68b197dab4aab90390ffbab`, with stable artifacts and fresh kernel replay of the complete `Autoform` import closure. The [audit record](../artifacts/interpreter-recovery/iterator-audit.json) identifies that revision and the complete local report. It excludes later generator-expression changes. Stale corpus provenance remained a separate gate as of 2026-09-26 (green at commit `34bd308`, 2026-10-21); this extension does not meet the arbitrary-codebase goal.

## Generator expressions

Generator expressions use the same frame compiler. Per Python's [expression rules](https://docs.python.org/3/reference/expressions.html#generator-expressions), creation evaluates the leftmost iterable and prepares its iterator; the body and later clauses stay suspended.

- Eagerness is no longer chosen from a consumer name. Core consumers resume through the ordinary interpreter, with short-circuit truth tests for `any`/`all` and exact integer accumulation for `sum`.
- Gaps: a custom length hint retains `iterator:length-hint`; non-integer sums retain `iterator:sum-type`; shared free-variable cells retain `genexpr:free-variable-cells`; async expressions retain `genexpr:async`. Historical ASTs must be re-exported to remove eager lowering.
- Implicit protocol calls use reserved names so source bindings of `iter`/`next` cannot replace them. Source and kernel regressions: `tests/test_source_generator_expressions.py`.

Validation (2026-09-22) passed: `lake build`, full Python suite, opt-in source comparisons and kernel proofs for generator expressions, existing generator/iterator source regressions, Python numeric source comparison, strict `Autoform.Runtime` audit (fresh replay, stable artifacts). The final expression test proves a sufficient smaller fuel budget in the kernel and transports it to the native run's fuel via the proved monotonicity theorem; no native observation is accepted as a proof. Reporting regressions also check suspended-body calls, lowering refusals and deeply nested ASTs. Full strict audit of commit `24bf6d0` passed on a stable, independent snapshot with fresh kernel replay of the complete `Autoform` import closure: [`generator-expression-audit.json`](../artifacts/interpreter-recovery/generator-expression-audit.json). Excludes later scope metadata and truth-protocol changes.

## Truth protocol

**Truth consumers.** Consumers now run declared `__bool__`/`__len__` methods between resumptions, including their mutations, exceptions and short-circuit behavior, and handle plain lists, tuples, dictionaries and strings. A source binding named `bool` cannot replace internal truth calls.

- Gaps: unknown truth protocols retain `truth:unresolved-protocol`; lengths above the portable signed 32-bit bound retain `truth:length-platform` until the target's `Py_ssize_t` width is represented.
- Not established: protocol-correct truth testing for every other Core condition or operator. Tests: `tests/test_source_truth_consumers.py`.

Validation of the truth-consumer correction passed: full Lean build (478 jobs); full Python suite (801 passed, 53 skipped, one expected failure); all 12 existing generator/iterator source regressions; new source comparison of 14 CPython observations with kernel proofs, plus two named-gap proofs; strict `Autoform.Runtime` audit (stable artifacts, fresh replay), which is scoped and not a full audit of the correction. Full strict audit of commit `2a431df` then passed on an independent, stable snapshot with fresh kernel replay of `Autoform`: [`truth-consumer-audit.json`](../artifacts/interpreter-recovery/truth-consumer-audit.json). Excludes the later condition extension.

**Truth conditions.** The subsequent condition extension routes `if`, `while`, conditional expressions, negation, Boolean operators, `__contains__` results, and the `__eq__` fallback for `!=` through effectful truth testing.

- Refinement rules include the resulting heap; fuel-monotonicity and exception-safety proofs cover the additional calls.
- The renderer uses separate value and branch forms, following CPython's [`codegen_jump_if`](https://github.com/python/cpython/blob/3.14/Python/codegen.c). A cached short-circuit answer survives temporary assignments and generator suspension; a later independent test of the materialized value calls the protocol again.
- Auxiliary helpers keep source operations in `analysisBody` and do not grow the source-function denominator. Tests: `tests/test_source_truth_conditions.py`.

The condition extension passed: full Lean build (478 jobs); full Python suite (804 passed, 54 skipped, one expected failure); all 18 generator, iterator, truth consumer and scope source regressions; new source test comparing 31 CPython results, each proved in the kernel, plus two named-gap results; strict `Autoform.Runtime` audit (stable artifacts, fresh replay). Input hashes and commands: [`truth-conditions-validation.json`](../artifacts/interpreter-recovery/truth-conditions-validation.json). Full strict audit of commit `4bc664a` then passed on a stable independent snapshot with fresh replay of the complete `Autoform` import closure: [`truth-conditions-audit.json`](../artifacts/interpreter-recovery/truth-conditions-audit.json). Complete regeneration of the four affected Python corpora remains a separate gate; their older renders differ from the current renderer.

## Scope metadata and auxiliary frame methods

Source metadata also distinguishes lambdas and comprehensions that share a line.

- When Python's public symbol table lacks a distinguishing column, the decoder gives those expressions separate lines in a temporary source copy and checks its parsed AST is identical before using its scope positions; the CPG and translated program still use the original source.
- Metadata lookup converts Joern's UTF-16 columns to Python AST UTF-8 byte columns, including supplementary Unicode characters.
- Source regressions: `examples/python_control/scope_collisions.py` and `tests/test_python_scope_metadata.py`.
- Ambiguity that cannot be removed without changing the AST remains a refusal; in particular, older Python parsers restrict newlines inside f-string expressions.
- Passed: opt-in Joern/CPython comparison and kernel proofs, signature/handler regressions, full Python suite. Metadata stayed identical for the earlier example files and the sampled largest files of the four existing Python corpus checkouts; this does not replace corpus re-landing.

Frame methods reside in `Program.auxiliaryFuncs`, outside the source-function coverage denominator.

- Original operations and explicit translation refusals stay in the owner's `analysisBody`; the interpreter executes `body`. Contract substitution updates both bodies and the auxiliary methods.
- The source-to-Core translation remains tested code, not a proved compiler.
- The language coverage report, external-call ranking and differential harness use this same analysis; generated helpers join call resolution but not the source population, and lowering refusals cannot vanish from hole counts.

## Exploratory evidence: Click and the expression slice

Exploratory Click comparison: [`click-prelude-export.json`](../artifacts/interpreter-recovery/click-prelude-export.json). Both exports use the same freshly parsed CPG; it records static translation changes only, not replacement evidence for the tracked corpus or a conformance claim. Scratch exports and logs: `/tmp/autoform-r4-evidence/`.

Validation of the recovered expression slice on 2026-09-22:

* `lake build` completed successfully, including the generated corpus specifications.
* `scripts/audit_all.py --module Autoform.Runtime --strict` passed, including fresh kernel replay. This scoped audit does not replace the completion target's full audit.
* `pytest tests/ -q` passed; the opt-in Python and C source numeric comparisons also passed, with kernel proofs of the Python observations.
* The public CLI assurance run for the temporary `PreludeRecovery` corpus completed its source, core-oracle, audit and contracts stages. Its mutation gate had survivors, so the final status is `completed_with_gaps`, not complete verification. Reproduce with `PYTHONPATH=src AUTOFORM_CASES=5 python -m autoform --workspace /tmp/autoform-prelude-validation assure /tmp/autoform-prelude-source PreludeRecovery --stage-timeout 600`; reports are under that workspace's `artifacts/pipeline/PreludeRecovery/`.

The computed-callee extension was then checked with the expanded Python source comparison (with kernel proofs), the production-gap tests, and a fresh Click export byte-identical to the recorded `after.json`. A second CLI run, `ValueCallRecovery`, passed its source, core-oracle, mutation, audit and contracts stages but reports `completed_with_gaps`: some functions are unexercised and sampled agreement is not a proof of transpiler faithfulness. Source: `/tmp/autoform-valuecall-source/valuecall.py`; same CLI command as above with workspace `/tmp/autoform-valuecall-validation` and module `ValueCallRecovery`.

## Oracle context and corpus re-land attempts

The differential driver, core oracle and generated specification context must carry `Program.properties` and `Program.excClasses` as well as the dialect, functions, builtin bases and globals address; omitting them made the oracle bypass property getters and reject represented user exceptions.

- The generated-driver tests in `tests/test_oracle_context_metadata.py` execute property reads and custom exceptions, including kernel proofs of both results.
- The native sampler also loads class-only files before attempting their methods (no free function or test suite needed).
- Passed: the three generated-driver tests, full Python suite (806 passed, 55 skipped, one expected failure), 478-job Lean build. Commands and input hashes: [`oracle-context-validation.json`](../artifacts/interpreter-recovery/oracle-context-validation.json).
- The first regenerated Cachetools and Click comparisons failed and stopped before specification regeneration; diagnostics and the Click comparison with corrected contexts are indexed in [`corpus-reland-diagnostics.json`](../artifacts/interpreter-recovery/corpus-reland-diagnostics.json). These are not completed re-lands: native module state, callback encoding and class attributes need investigation before remaining mismatches can be classed as interpreter defects or mismatched inputs.

## Object lookup

Python attribute calls now look up and save an ordinary callable attribute before executing its arguments.

- Instance fields can shadow ordinary methods, properties run before instance-field reads, and bound methods and getters retain the lexical captures of local classes.
- Missing Python methods no longer resolve to unrelated functions or constructors with the same suffix.
- Container methods keep their dedicated path; a user-defined method on a represented container subclass uses attribute lookup.
- The exporter preserves the source attribute expression when Joern adds a synthetic `METHOD_REF` beside it. Such an annotation previously replaced a property read with an inferred function value.
- Attribute lookup and legacy method-name classification use structural character-list helpers so the new paths reduce in kernel proofs.
- The Counter representation now excludes extra instance fields and container payloads. Its method-call rule also requires that the globals frame does not override the class method. These conditions prevent field shadowing from invalidating the proof; the end-to-end `total` result and its fuel bound are unchanged.
- Generic accessor rules require the accessed name to be absent from the program's property table, since a property can run arbitrary code even when an instance field exists.
- `tests/test_source_object_lookup.py` checks source execution against CPython and proves those observations in the kernel. Separate heap probes cover an instance dictionary entry shadowed by a property and a represented container subclass method.
- Not established: inheritance/MRO, qualified class identity, dynamic descriptors, custom attribute hooks, or general class metadata. Calls with arguments lifted into compiler statement preludes still need a separate lookup-order review.

The object-lookup checkpoint passed the full Python suite, source and kernel probes, protocol regressions and the 478-job Lean build; a strict fresh-kernel replay of the complete `Autoform` import closure accepted 7,153 declarations with stable inputs. Commands, input hashes, failed attempts and end-to-end pipeline status: [`object-lookup-validation.json`](../artifacts/interpreter-recovery/object-lookup-validation.json) and [`object-lookup-audit.json`](../artifacts/interpreter-recovery/object-lookup-audit.json). As of 2026-09-26 the existing corpus render and provenance gates still failed (both were green at commit `34bd308`, 2026-10-21, after the re-lands recorded in `git log --grep re-land`); this checkpoint does not claim a completed re-land or completion of the arbitrary-codebase goal.

The packaged `ObjectLookupRecovery` pipeline completed its native comparison, generated proofs, core oracle, restored build and strict scoped kernel audit. Its mutation run found survivors and untested subjects (including field writes that return-value-only observations do not distinguish), so the status remains `completed_with_gaps`. The earlier mutation timeout and its completed rerun are both in the validation artifact.

## Integrity checks and the stale-corpus gate

Current integrity checks must continue to distinguish stale and missing evidence.

- `check_provenance.py` rejects the four tracked Python corpora whose exporter pin is stale; regenerate their complete evidence with `scripts/reland_corpus.sh`. Do not update only their hashes.
- The re-land script now validates the selected artifact with `check_provenance.py --strict --artifact ast-<Module>.json`, so unrelated stale corpora do not interrupt that corpus's regeneration. It records specification pins only with `check_specs_fresh.py --record --corpus <Module>`.
- Default checks remain repository-wide; the selected checks explicitly report their scope and cannot establish the full gate. Regression checks: `tests/test_reland_scope.py`.
- Local scratch ASTs without manifest entries are reported as unverifiable by `check_render.py`. The docs/spec freshness checks do not establish that the current interpreter agrees with every source corpus.

## Native sampler deadlines

The native sampler now runs on the main thread, where signal deadlines can interrupt synthesized calls; the old large-stack worker was obsolete once AST decoding and traversal became iterative.

- Random free-function sampling now uses the same deadline as constructed calls; a timeout or unavailable deadline is a recorded skip, never a source exception. Reports identify the changed sample as `python-deadlines-v4`.
- These signal deadlines do not replace the pipeline's external process timeout.
- `tests/test_native_deadlines.py` runs a blocking native call through the CLI while reading an AST deeper than Python's recursion limit; the [validation report](../artifacts/interpreter-recovery/native-deadline-validation.json) records the focused checks and full Python suite.

## Cachetools and inherited lookup (as of 2026-09-26)

As of 2026-09-26, a fresh Cachetools export under the first object-lookup change still failed its existing `Cache.__init__` conformance theorem (Cachetools was since re-landed with its specs proved: `d5bc3f2` on 2026-10-09 and `b472443` on 2026-10-10). Its class-value read of `Cache.getsizeof` reaches an unmodeled field branch. A separate diagnostic sample also reports inherited-attribute divergences; this has not completed a corpus re-land. The [diagnostic report](../artifacts/interpreter-recovery/cachetools-object-lookup-diagnostic.json) preserves the failing theorem, sample size, per-function divergences and input hashes.

Minimal [inherited-lookup probes](../artifacts/interpreter-recovery/inherited-lookup-diagnostic.json) confirm two missing behaviors on the fresh Cachetools model:

| Class | `getsizeof` / `timer` inherited read |
|---|---|
| base classes | resolve |
| `FIFOCache`, `TTLCache` | incorrectly raise `AttributeError` |

Correcting this requires class identity, ordered base metadata and descriptor lookup together; a global method-name fallback would bind unrelated functions. These probes do not claim to explain every divergent corpus call. Without class metadata that exception is now the named gap `field:<attr>:unresolved-inheritance` (docs/languages.md §16.A), so a legacy model reports the missing hierarchy instead of asserting an exception.

## Later checkpoints

| Change | What it does | Validation artifact and limits |
|---|---|---|
| Bound calls | Python method calls with compiler-lifted argument statements now save the callable attribute before those statements. Saved methods on modeled builtin containers and runtime iterators retain their receiver. | [bound-call validation](../artifacts/interpreter-recovery/bound-call-validation.json): source comparisons, kernel observations, a full Lean build, a fresh full kernel audit. Packaged pipeline completes with mutation and assurance gaps; constructor post-state and untested theorem subjects remain limitations. Inherited builtin descriptors on user subclasses and general attribute hooks remain open. |
| Class attributes | Class values expose their own translated callable attributes through exact qualified owners. Saved static methods, unbound methods, classmethods and captured local static methods pass the source and kernel probes. | [class-attribute validation](../artifacts/interpreter-recovery/class-attribute-validation.json): full Python suite, full Lean build, fresh full kernel audit, main checkout verification. The unchanged stored `Cache.__init__` observations also replay and prove with this reader; the earlier failed corpus re-land has not been promoted. Pipeline still has mutation and assurance gaps. Inheritance, descriptor objects and captured unbound methods remain outside this change. |
| Source identity | Corpus identities distinguish a clean tracked source subtree from an ignored, untracked, or changed tree inside a surrounding checkout. The latter receives a content digest, and a missing source root is refused. | [source-identity validation](../artifacts/interpreter-recovery/source-identity-validation.json): Git and native-report regression checks. Existing provenance records have not been re-pinned; affected corpora need regeneration. |
| Native tracing | Distinguishes an executed return instruction from an exception unwind, so a handled exception followed by `return None` is recorded as a return. Python reports append `+trace-returns-v1` to their measurement basis. | [trace validation](../artifacts/interpreter-recovery/native-trace-validation.json): actual CPython trace-event checks. Ambiguous unwind types and suspended generator/coroutine frames remain counted gaps. Receiver post-state observations remain necessary to detect constructor mutations that preserve the return value. |
| Inheritance and slots | Integrated in the main worktree. Qualified classes use C3 lookup, slot storage follows declaring-class identity, and saved local callables retain their runtime binding. Class-valued outcomes are compared by exact qualified declaration. | [integration validation](../artifacts/interpreter-recovery/integration-validation.json): full Python suite, source regressions, completed full builds and fresh kernel audits. The packaged pipeline has no native divergences or open conformance proof obligations, while mutation and assurance gaps remain recorded. The native heap-observation extension is now also in the main worktree. |

## Native heap observations

Native conformance observations now compare the complete rooted input and final object graphs alongside the result. This detects lost mutations even when the return value is unchanged, and preserves aliases, cycles, detached input objects and newly reachable allocations. Function values require unique source identities and representable, unchanged metadata; unsupported state remains an explicit gap. The [observation model](native-heap-observations.md) defines the exact scope.

The [final graph validation](../artifacts/interpreter-recovery/native-heap-final-validation.json) records the full Python suite, source comparisons and kernel proofs, mutation checks, completed full Lean build, and fresh strict audit of the complete Autoform import closure. The main worktree's source and compiled artifacts were verified against that audit after promotion and its local build. This does not establish the arbitrary-codebase goal or repair stale corpus evidence.

## Module namespaces and compiler rewrite

A separate [module namespace diagnostic](../artifacts/interpreter-recovery/module-namespace-diagnostic.json) confirmed that unqualified globals from different modules could collide. The [namespace repair](python-module-namespaces.md) now accompanies the shared [compiler simplification](compiler-rewrite.md). Their [validation report](../artifacts/compiler-rewrite/validation.json) records source regressions, the complete tooling test suite, all supported language fixture pipelines, package checks and a fresh scoped kernel audit. The earlier heap-observation audit remains evidence for its unchanged Lean source and compiled artifacts; it does not include these later compiler checks.
