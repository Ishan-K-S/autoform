# autoformalize: code → English → Lean statements → checks → proofs

`autoform autoformalize` (also `python -m autoform.nl`) reads a repository, writes English specifications of its functions, turns each English property into a Lean statement, checks it on concrete inputs against both a Lean model and the real code, tries to prove the statements that survive, and reports what it found. Code lives in `src/autoform/nl/`; the stage contracts are in `src/autoform/nl/schema.py`.

## Pipeline

```mermaid
flowchart TD
    SRC["source"] --> M["model (default)<br/>AI-written Lean def per function,<br/>validated against real runs<br/>+ a second translation"]
    SRC --> D["translate (--deep)<br/>Joern to Core, run by runFunc"]
    M --> T["translation.json"]
    D --> T
    T --> DS["describe: english.json<br/>English from docs, tests, implementation (untrusted)"]
    DS --> F["formalize: statements.json<br/>Lean statements over call_template (must elaborate)"]
    F --> C["check: checks.json<br/>bounded decide +kernel + real CPython runs"]
    C --> P["prove: proofs.json<br/>prover agent; kernel re-checks every proof"]
    P --> R["refine: refine.json<br/>(--deep-too) L1"]
    R --> E["emit: emit.json<br/>pytest tests in tests/autoform_generated/"]
    E --> RP["report: report.json, report.md"]
```

*L1 = model proved equal to the deep translation. `emit` runs the tests with the real interpreter.*

With a judge (`--judge`, on by default from the CLI) two stages join:

```mermaid
flowchart LR
    DS["describe"] --> SEL["select: selection.json<br/>rank + budget English properties"]
    SEL --> FC["formalize ... check"]
    FC --> ADJ["adjudicate: adjudication.json<br/>classify counterexamples, repair"]
    ADJ --> PR["prove<br/>original + repaired statements,<br/>highest utility first"]
    PR --> RP["report"]
```

Each stage reads and writes JSON in one run directory (default `artifacts/nl/<Module>`). `run.json` records each stage's input hash, output hash, status, time and spend. A rerun skips any stage whose inputs and outputs are unchanged; a failed stage does not stop the rest (later stages run on whatever exists, and the report is always written).

## Concurrency and failure handling

Every stage reaches the model through `autoform.nl.llm.ask`, which handles load and failure once, for all of them:

```mermaid
flowchart LR
    S["stage call<br/>(identical in-flight calls<br/>share one backend call)"] --> G["gate: at most<br/>AUTOFORM_LLM_CONCURRENCY (8)"]
    G --> B["backend"]
    B -->|"transient failure"| RT["full-jitter backoff,<br/>up to AUTOFORM_LLM_RETRIES (3)"]
    RT --> G
    B -->|"refusal, bad key, exhausted plan,<br/>timeout, unparseable"| FF["fail at once"]
    B -->|"ok"| CA["cache (atomic write)"]
```

- **Backpressure.** At most `AUTOFORM_LLM_CONCURRENCY` backend calls (default 8) run at a time across the whole process, whatever the stages' own `--parallel` values add up to; a caller over the limit waits. The limit adapts: a rate-limit or overload response halves it (at most once every two seconds, so one burst counts once), and each `limit` successes win one slot back, up to the configured maximum.
- **Retries.** A transient failure (rate limit, overloaded or 5xx response, dropped connection) is retried up to `AUTOFORM_LLM_RETRIES` times (default 3) after a full-jitter exponential backoff, using the server's `retry-after` when it sends one. The wait happens outside the gate, so a call waiting to retry holds no slot. A refusal, a bad key, an exhausted plan, a timeout and an unparseable answer fail at once. A failed attempt costs nothing and is never cached.
- **Single flight.** Concurrent identical calls (same prompt and options) share one backend call; the others read its cached answer at no cost.
- **The cache.** Entries are written atomically, and an entry that cannot be read is treated as a miss, so a crash mid-write costs one re-ask, not the run.

The `describe` stage keeps a sliding window of `--parallel` batches in flight, refilled as each finishes, instead of waiting for the slowest batch of a wave; the budget is still checked before every submission, and its output does not depend on completion order.

## The model stage

`src/autoform/nl/model.py` (`python -m autoform.nl.model <src> --out DIR [--tests DIR]`):

```mermaid
flowchart LR
    D1["1 Discovery<br/>ast + static screen"] --> A["2 Translation A<br/>AI-written Lean def"]
    A --> DP["3 Dispatcher<br/>generated call"]
    DP --> DV["4 Differential validation<br/>CPython vs model #eval"]
    DV -->|"counterexamples,<br/>up to --repairs rounds"| A
    DV --> B["5 Translation B<br/>independent, code alone"]
    B --> SC["second_translation:<br/>agrees with A?"]
```

1. **Discovery** with Python's `ast`: every top-level function, method, property getter and constructor, named `path/mod.py:<module>.Class.meth` like the deep translation. A static screen skips generators, closures, classmethods, property setters, decorated functions and anything that touches I/O, time, randomness, subprocesses, the network, files or module-level state, transitively through repository callees, through the constructor that builds a method's receiver (a `timer=time.monotonic` default excludes every method of that class), and through repository classes a function instantiates whose methods have such effects. Classes with a builtin base (`dict`, `list`, ...) and exception classes are skipped. Every reason is kept in `translation.notes` and counted in `model.meta.json` (`skip_reasons`).
2. **Translation A.** The model states in English what the function computes, then writes a plain Lean `def`: `Int` for Python int, `Bool`, `String`, `Option`, `List`, tuples, `Val` for genuinely mixed values, `Fl` (IEEE bits) only for floats; raising is `Except String τ` with the exact exception class name; `//` and `%` are `Int.fdiv` and `Int.fmod`. Callees are translated first and offered to the caller.
3. **Dispatcher.** Generated, not written by the model: `call : String → List Val → EResult` decodes arguments (a wrong shape is `.hole "nl:arg-type"`), runs the def and encodes the result (`.error e` becomes `.exn (.str e)`). Everything is structurally recursive, so the kernel evaluates `call` (`decide +kernel`); a few points per function are checked so.
4. **Differential validation.** Inputs are the argument tuples observed while the repo's own tests run under a tracer, plus typed boundary values. The real function runs in CPython (subprocess, per-call timeout), the model in one batched `#eval`, and outcomes are compared exactly. Counterexamples go back to the model for up to `--repairs` rounds.
5. **Translation B.** An independent translation from the code alone runs on the same inputs; `second_translation` records whether it agrees with A.

Tests may live outside the source tree: `--tests DIR` (repeatable, also on `autoform autoformalize`) adds test directories; they are traced for inputs and their lines are shown to the model and to describe. `AUTOFORM_PYTHON` selects the interpreter that runs the code under test (tracer, differential runner, check-stage runtime), e.g. a newer Python than the one running autoform.

### Methods and objects

- **Structures.** Each repository class with an attempted method gets a generated Lean `structure S_<Class>` with one field `f_<attr>` per instance attribute (all attributes along the repository MRO; private names mangled as CPython does, e.g. `_Cache__data`). The attribute set and field types come from the receiver states the tracer records (before every traced method call and after every traced `__init__`): the most common attribute set wins, and each type is the join of the observed values' types (`Int`, `Dict Val Val`, `Option Int`, ...; mixed → `Val`). Structures are validated in Lean: they must elaborate (else fields fall back to `Val`), and observed states must round-trip through the generated `dObj_S`/`eObj_S` (`structures.*.roundtrip_ok` in `model.meta.json`). Without observations, the attributes assigned in the class's code are used, typed `Val`.
- **Methods** are plain Lean functions whose first parameter is `self : S_<Class>`. A method that can change its receiver declares `"mutates": true` and returns `τ × S_<Class>` (or `Except String (τ × S_<Class>)`): the Python result and the receiver after the call (state threading); others return just `τ`. A constructor (`__init__`) takes the arguments after `self` and returns `S_<Class>`. Exceptions are `Except String`.
- **Inheritance.** Fields and method lookup follow the repository MRO. Bases outside the repository (e.g. `collections.abc.MutableMapping`) contribute nothing: a receiver call to a method only such a base defines (`self.popitem()` in `Cache.__setitem__`) is *unmodelled*: the model returns `.error "nl:unmodelled"` on that path, the dispatcher turns it into `.hole "nl:unmodelled"`, and those inputs are excluded from the comparison (counted in the notes). Methods the class itself overrides (`get`, `pop`, ...) are modelled.
- **Dispatcher.** `call "<method>" (self :: args)` returns the Python result; `call "<method>#post" (self :: args)` returns `.tuple [result, receiver after the call]`. A constructor's entry returns the new object.
- **Statements about methods** range over real receivers. The formalize stage adds `(Autoform.NLModel.<M>.dObj_S_<Class> self).isSome` to the precondition. Without it, `self` would range over every `Val`: for `.unit` the dispatcher returns a hole and the statement is false for a reason that says nothing about the code. Class invariants that the decoder does not enforce (e.g. a size field that matches the stored data) still have to be stated in `pre`.
- **Differential testing.** A method's inputs start with a receiver state; CPython rebuilds the receiver without running `__init__` (`__new__`, then each recorded attribute is set; container attributes get their recorded exact type back, e.g. `OrderedDict`), runs the method, and reports the result AND the receiver afterwards. Both are compared with the model's `#post` entry. Traced receivers whose attributes do not fit the structure, and outcomes whose object has attributes outside it, are skipped and counted. Boundary inputs pair recorded receivers with typed argument values. A trailing argument that is the parameter's own unencodable default (a sentinel `object()`, a function alias such as `cache_setitem=Cache.__setitem__`) is dropped from traced calls, so the call replays with its default.

### Data encoding (`pyvalues.py`, the prelude of every model module)

| Python | Lean model type | `Val` |
|---|---|---|
| int / bool / str / None | `Int` / `Bool` / `String` / `Unit`, `Option τ` | `.int` / `.bool` / `.str` / `.unit` |
| float | `Fl` (IEEE bits) | `.float` |
| fixed tuple | `τ × σ` (≤ 4) | `.tuple [..]` |
| variable tuple | `Tuple τ` (= `List τ`) | `.tuple [..]` |
| list | `List τ` | `.list [..]` |
| dict | `Dict κ ν` (= `List (κ × ν)`, insertion order) | `.dict [(k, v), ..]` in insertion order |
| set / frozenset | `PySet τ` / `FrozenSet τ` (= `List τ`) | `.bobj "set" (.list elems)` |
| bytes | `Bytes` (= `List Nat`) | `.bobj "bytes" (.list [.int b, ..])` |
| object of a modelled class | `S_<Class>` | `.bobj "obj:<module>.<Class>" (.dict [(.str attr, v), ..])` |

- Sets are encoded with elements sorted by canonical string and deduplicated, on both sides (the Lean encoder normalizes whatever list the model keeps), so equal sets have equal encodings; mixed-type elements equal in Python (`1`, `True`, `1.0`) are refused by the tracer. Object attributes are sorted by name. The check stage encodes real CPython outcomes the same way, so its runtime comparison covers every type in the table.
- Statements can use the helpers `vField o "attr"`, `vGet d k`, `vHas d k`, `vLen v`, `vKeys d` and `vElems v` (opened by `schema.lean_opens`), and `Val` binders, whose check-stage domain is the function's validated sample inputs (`FunctionInfo.samples`); a statement with `"entry": "post"` is about the receiver after the call.
- The module is `Autoform/NLModel/<M>.lean` (a build product, not tracked), built with `lake build Autoform.NLModel.<M>`. Later stages import the module that the translation's `call_template` names (`schema.lean_imports`).

## Trust levels

Every function gets a level, and every statement inherits one:

```mermaid
flowchart LR
    N["none<br/>no validated model:<br/>nothing reliable"]
    L0["L0<br/>proof about AI-written model;<br/>agreed on N tested inputs +<br/>second translation (evidence)"]
    L0 --> L1["L1<br/>kernel-proved equal to<br/>deep translation"]
    DP["deep<br/>statement about the<br/>deep translation (--deep)"]
```

| level | meaning |
|---|---|
| **L1** | The model is proved, by the kernel, equal to the deep translation for the statement's argument shape (`theorem l1_<f> : ∀ a b, Model.call "f" [.int a, .int b] = <deep call> …`). Proofs about the model therefore hold for the deep translation. Fidelity rests on the deep translator and the Core interpreter, both differentially tested separately. |
| **L0** | The proof is about an AI-written model. That model agreed with the real code on every one of N tested inputs and with an independent second translation. This is evidence of fidelity, not proof. |
| deep | The statement is about the deep translation itself (`--deep`). |
| none | No validated model. Results say nothing reliable about the code. |

Only the kernel sets PROVED, BOUNDED_HOLDS or REFUTED_MODEL. The English and the Lean statements are untrusted: a statement may not mean what its English says.

## Findings

Listed in this order:

1. **Potential bugs:** statements refuted on a validated model (or on the deep translation) whose English came from docs or tests; the code contradicts what its documentation says. With a judge the rule is stricter: the judge must also read the counterexample as REAL_BUG with a confident intent (cross-validation, below); REAL_BUG without that support is listed as a *suspected bug*.
2. **Model defects:** statements with status REFUTED_RUNTIME only. The statement holds on the model but fails on a real run, so model and code disagree. Listed separately; not bug reports.
3. Refutations whose English was read off the implementation, and refutations on a model that did not validate, are listed last.

## Selection, budget, adjudication and repair (`judge.py`, `repair.py`)

The judge is the harness's typed-decision judge (`autoform.harness.judge`, see [`harness.md`](harness.md)): a state, a question and typed options go in, one score per option comes out.

| `--judge` | Behaviour |
|---|---|
| `semif` | SemIf/OpenJev (Qwen3.5-4B on MLX from `~/semif/.venv`; weights load once per run) |
| `heuristic` | The deterministic priors each decision computes anyway (offline, reproducible) |
| `replay:PATH` | Re-reads the scores of a previous `decisions.jsonl` |
| `auto` (default) | SemIf when it is installed |
| `none` | Turns both stages off |

**Trust: the judge never sets a status.** It chooses what to formalize first, how to read a counterexample and which repair to try. PROVED, BOUNDED_HOLDS and REFUTED_* still come only from Lean (elaboration, `decide +kernel`, kernel-checked proofs) and real executions. A repaired property is a new, separately checked statement; the refuted original stays refuted.

### Selection (`select`)

Per function the judge sees the *interface* only (name, signature, docstring, tests, callers), never the body: shown `return True`, a judge rates "always returns True" as the intended contract. Three kinds of decision:

| decision | over | options |
|---|---|---|
| `PROPERTY_JUDGMENT` | each English property | USEFUL_PROPERTY, SECURITY_RELEVANT, TRIVIAL, UNSUPPORTED_BY_EVIDENCE, TOO_STRONG, TOO_WEAK, LIKELY_VACUOUS |
| `PROPERTY_SELECTION` | the function's properties, listwise | which is most worth proving |
| `INTENT_SELECTION` | each group of mutually incompatible properties | which reading is intended |

Two properties are incompatible when they state different outcomes for the same call on the same condition or domain ("If b is 0, f(a, b) raises …" / "… returns 0"; "For all integers a and b, add(a, b) returns a + b" / "… a − b"). "Returns an integer" is compatible with any specific value. The utility is

    U = .30·Useful + .25·Security + .20·Selection + .20·Evidence + .10·Nontrivial
        − .10·Unsupported − .05·TooStrong − .10·(implementation-only evidence)
        + .10 if the chosen intent of its rival group, − .15 if a losing reading

where Evidence weighs tests .5, docstring .4, callers .3, comments .2, name .15 (capped at 1), and Security is at least .5 when the property, name or docstring mentions an authorization, validation or integrity term.

### Budget (`--budget-usd`, `--max-properties-per-function`)

The budget covers the whole run, including the earlier cost of stages resumed from a previous run.

| Knob | Value / role |
|---|---|
| Proving reserve | When proving is on, selection holds back `AUTOFORM_PROVE_SHARE` (default 0.4) of what is left after `describe`. Formalize and repairs may not spend it, so the prove stage always gets money |
| `AUTOFORM_EST_FORMALIZE_USD` | Estimate per property's formalize cost, default $0.08 (measured on cachetools) |
| Proof payment | From the reserve and anything formalize left unspent |
| `AUTOFORM_PROVE_CALL_CAP_USD` | Each agent call reserves its own cap before it starts: the smaller of this (default $1.50) and what is left. Passed to `claude --max-budget-usd`, so no call can spend more than it reserved |
| `AUTOFORM_EST_PROVE_USD` | A call starts only if at least this (default $0.60) is left |

Priority is utility × 0.85^rank, where rank is the property's place inside its function, so the best property of each function comes before the third-best of another. Properties are admitted in priority order until the next estimate would exceed the budget less the reserve; that one and every later one are skipped ("budget: estimated $X would exceed $B"). A property past the per-function cap is skipped with that reason. Then the money is actually spent in the same order:

- `formalize` runs the admitted properties in waves of three and stops once its measured spend reaches the remaining budget less the reserve; the rest are recorded in `budget.json`. It checks spend between waves of three calls, so it can overshoot by at most one wave (about $0.25).
- `adjudicate` formalizes a repair only if one more formalization fits.
- `prove` receives the statements (original and repaired) in utility order, and the prover stops starting agent calls when the budget is gone. Those statements are SKIPPED with `budget exhausted` in the reason, and counted as "not attempted (budget)", not as failed proofs. Proving cannot overshoot, because every call is capped by its reservation.

The report's **Spent vs budget** section lists the budget, the spend per stage, the planned spend and every skip with its stage and reason; each function lists its skipped properties.

### Counterexample adjudication (`adjudicate`)

```mermaid
flowchart TD
    X["REFUTED_MODEL / REFUTED_RUNTIME statement"] --> G["deterministic gates"]
    G --> J["judge: COUNTEREXAMPLE_CLASSIFICATION<br/>(sees source, English, pre/post,<br/>counterexample, model and real outcomes)"]
    J --> RB["REAL_BUG"]
    J --> IM["INCOMPLETE_MODEL"]
    J --> BS["BAD_SPEC / MISSING_PRECONDITION"]
    RB -->|"cross-validated"| FD["finding"]
    RB -->|"not cross-validated"| SB["suspected bug (never repaired)"]
    IM --> MD["MODEL_DEFECT_CLASSIFICATION<br/>+ report entry naming the model"]
    BS --> RP["repair"]
```

For each REFUTED_MODEL / REFUTED_RUNTIME statement, deterministic gates run first:

| fact | allowed classes |
|---|---|
| REFUTED_RUNTIME only (holds on the model, fails on the code) | INCOMPLETE_MODEL (forced) |
| the model's outcome at the witness is a hole or out of fuel | INCOMPLETE_MODEL (forced) |
| the real code satisfies the statement on every checked input | INCOMPLETE_MODEL (forced) |
| otherwise | REAL_BUG, BAD_SPEC |
| … and the witness lies outside the inputs the docstring or tests use (or none is known) | + MISSING_PRECONDITION |
| … and the real code was not run | + ABSTRACTION_ARTIFACT |
| the property lost its INTENT_SELECTION | − REAL_BUG |

The tested domain is read from the literal arguments of calls in the tests and doctest examples (per parameter: its types, the numeric range, and for strings the values themselves); the documented domain from phrases like "b must be nonzero". The judge (`COUNTEREXAMPLE_CLASSIFICATION`) then chooses among the allowed classes, shown the function source, the English, the Lean pre/postcondition, the counterexample, the model's and the real code's outcomes.

- **REAL_BUG** becomes a *finding* only if cross-validated: the property has evidence other than "implementation", and its intent is confident (it is the chosen reading of its rival group with probability ≥ 0.8, or it has no rival and was not judged UNSUPPORTED_BY_EVIDENCE or TOO_STRONG). Otherwise it is a *suspected bug* for review. A REAL_BUG is never repaired.
- **INCOMPLETE_MODEL** gets a `MODEL_DEFECT_CLASSIFICATION` (hole ⇒ UNMODELED_CONSTRUCT or FRONTEND_MISTRANSLATION; out of fuel ⇒ FUEL_BOUND; otherwise SEMANTICS_MISMATCH or FRONTEND_MISTRANSLATION) and a report entry naming the model (the AI-written def, or the deep translation). Repairing models is the model stage's job.
- **BAD_SPEC / MISSING_PRECONDITION** are repaired.

### Repair

Candidates are restatements of the English, generated deterministically:

- a precondition from the code's own guards (`if C: raise` ⇒ `not C`; `assert C` ⇒ `C`; `if C: return …` ⇒ `C` or `not C`), from the docstring ("b must be nonzero" ⇒ `b != 0`), or from the tested domain (`x >= 0`, `x > 0`, `lo <= x <= hi` from the tested values);
- a weakening: one direction of "exactly when" / "if and only if", or allowing the exception the model raised at the witness;
- REJECT (the property does not describe intended behavior).

```mermaid
flowchart LR
    C["candidates"] --> PS["PRECONDITION_SELECTION<br/>(if several preconditions)"]
    PS --> RS["REPAIR_SELECTION<br/>vs weakenings and REJECT"]
    RS --> FC["formalize, check (p2 to p2_r1), later prove"]
    FC -->|"refuted again"| AD["adjudicate again<br/>(up to --repair-rounds, default 2)"]
    AD --> C
    AD -->|"after last round"| RL["classified, not repaired<br/>(repair_limit)"]
```

A precondition that mentions a witness value found nowhere in the code, docstring, tests or English is never offered, and neither is one the witness satisfies (it would not exclude the counterexample). Every repaired property and statement keeps a `parent` link, and the report shows the lineage. Each classification and repair choice carries its margin (top-1 minus top-2 probability); a repair chosen with a margin below 0.02 is marked "a tie: review" (SemIf's bf16 logits do tie, and the tie then falls to the first option).

### Decision log and JEVBench

Every judge decision (task, state, options, scores, choice, backend; forced ones included) goes to `decisions-select.jsonl` / `decisions-adjudicate.jsonl`. At the end of the run they are joined with the verifier outcomes into `decisions.jsonl`, and `jevbench.jsonl` labels each unforced decision where verification settles it: the harness rules (`harness/bench.py`: an established statement ⇒ USEFUL/SECURITY acceptable; the class whose repair was then established ⇒ right, refuted again ⇒ wrong; …), plus:

| task | rule added for this flow |
|---|---|
| `PROPERTY_JUDGMENT` | skipped for budget/cap or never formalized ⇒ unlabeled; UNCHECKABLE ⇒ unlabeled (a precondition no domain point meets may be vacuous, or the finite domain may miss the one input it is about); refutation attributed to the model ⇒ unlabeled |
| `COUNTEREXAMPLE_CLASSIFICATION`, `REPAIR_SELECTION`, `PRECONDITION_SELECTION` | repaired statement REFUTED_RUNTIME (a model defect) ⇒ unlabeled; repair did not elaborate ⇒ unlabeled; repair skipped for budget ⇒ unlabeled |

`python -m autoform.harness.bench fit-temperature <run>/jevbench.jsonl --out t.json` fits per-task temperatures from these rows, as for the harness.

## The emit stage (`emit.py`)

The flow the autoformalizer feeds into is deterministic: the model's properties become ordinary tests of the target project, those tests are traced by `scripts/synth_specs.py` like any other test, and the kernel proves what it can from the observations. The model never produces a number the reports quote; the emit stage produces tests that either pass under CPython or are reported as failing.

A statement is emitted when its check status is BOUNDED_HOLDS, or when it is a repair the adjudication stage accepted (`adjudication.json`); refuted, uncheckable and unelaborated statements are listed in `emit.json` by name with the reason (a refuted statement names its counterexample and, if it was repaired, the repair's id). For each emitted statement:

```mermaid
flowchart TD
    S["emitted statement"] --> CT["Concrete tests<br/>(points where pre and post both true)"]
    S --> HY["Hypothesis test<br/>(only if all binders Int/Nat/Bool/String<br/>and pyprop translation agrees with Lean)"]
    CT --> DD["Deduplication against target's own suite"]
    DD --> RUN["Run with real interpreter"]
    HY --> RUN
    RUN --> OK["pass: evidence"]
    RUN --> FL["failing or erroring test:<br/>status FAILING (a finding)"]
```

- **Concrete tests.** The check stage's domain is rebuilt (same `binders`, same `--domain-size`) and the real function is run on it again. For every point with a faithful CPython outcome, Lean evaluates the statement's own `pre_`/`post_` definitions on that outcome (one `#eval` per function, in `<run>/emit/`); the points where `pre` and `post` are both true become tests. A test rebuilds the arguments from their recorded encodings (a receiver from its attributes, without `__init__`), calls the function and asserts the recorded outcome exactly: the value with its type (`1` is not `True`), or the exception class; for a `#post` statement also the receiver's attributes after the call. Points outside the precondition are counted (`points_outside_pre`), never emitted.
- **Hypothesis test.** When every binder is Int/Nat/Bool/String, `pyprop.py` translates `pre`/`post` into Python (`match` on `EResult`/`Val`/`Option`/lists, `&&`/`||`/`!`, `decide`, comparisons, Int arithmetic with Lean's Euclidean `/` and `%` and `Int.fdiv`/`fmod`/`tdiv`/`tmod`, strings, list methods, `if`/`let`/`fun`, the `vField` family). The translation is accepted only if it agrees with Lean's evaluation on every concrete point with a real outcome and at least one of those points satisfied `pre`; otherwise the property test is withheld and the reason recorded (`hypothesis` per statement, `hypothesis_withheld` in the counts). The test is `@given` over the typed binders with `assume(pre)` and `assert post`, `derandomize=True`, and lives in `test_<module>_properties.py`, which `pytest.importorskip`s hypothesis.
- **Provenance.** Each docstring carries the English property, the statement id and function, the evidence (`kernel-proved for all inputs` when the prove stage proved it, else the bounded check and its point count), the run id (`run.json`'s `id`), the model name and the formalize prompt hash (`Statement.prompt_hash`, the `llm` cache key of the prompt that produced the statement; for runs that predate the field it is rebuilt from the run's inputs and marked `(rebuilt)`).
- **Deduplication.** The target's own suite (`<source>/tests`, `<source>/test` and every `--tests DIR`) is traced with the model stage's tracer, without its per-function cap, and a concrete test whose argument tuple the suite already produced is not emitted (`points_deduplicated`). The generated directory is removed before tracing, so a previous emission never deduplicates itself.
- **Run.** The generated files are run with the real interpreter (`AUTOFORM_PYTHON`, else the one running autoform; `PYTHONPATH` set to the import root) and every test's result is recorded. A statement with a failing or erroring test has status FAILING; it is a finding of this stage, not something to drop. The counts (`emitted`, `tests`, `tests_passed`, `tests_failed`, ...) are in `emit.json`, in `run.json` (`stages.emit.summary`) and in the report.

Files go to `<source>/tests/autoform_generated/` (a package, so `test_<module>.py` cannot collide with a module of the same name in the target's suite) or to `--emit-dir DIR`; `--no-emit` disables the stage. The stage needs real executions: with `--no-runtime` every survivor is recorded as not emitted. Languages other than Python are not emitted. The stage can be rerun alone: `python -m autoform.nl.emit <run-dir> [--emit-dir DIR] [--tests DIR] [--domain-size N] [--lean-root DIR] [--python PY] [--no-run]` (`--no-run` writes the tests without running them).

To feed the observations back, pass the generated directory to the synthesizer like any test suite (`scripts/synth_specs.py <ast> <source> <Module> --tests DIR` takes one directory: copy or link the generated package next to the suite's tests).

## The L1 step (`refine.py`, `--deep-too`)

L1 is attempted for each function that has both a VALIDATED model and a hole-free, call-closed deep translation.

```mermaid
flowchart LR
    ST["statement per argument shape<br/>model signature + every binder shape used<br/>RHS: deep call_template<br/>(Autoform.NL.M.call if module state read)"] --> BC["bounded decide +kernel<br/>over check domain"]
    BC -->|"model disagrees"| SK["skipped"]
    BC -->|"passes"| PV["same prover as prove stage"]
    PV -->|"every shape proved"| L1["level L1"]
    PV -->|"otherwise"| L0["stays L0, reason recorded"]
```

The right-hand side is the deep translation's `call_template`, which is the initialized-heap entry `Autoform.NL.<M>.call` when the function reads module state. Before any agent call, a bounded `decide +kernel` check runs over the check stage's domain, and a model that disagrees with the deep translation there is skipped.

## Prerequisites

- Lean 4 via elan (`lake` on PATH or in `~/.elan/bin`), and this checkout built with `lake build` (the model modules import `Autoform.NL.Basis`).
- A model backend (see [Backends and budget](#backends-and-budget)): the `claude` CLI (`AUTOFORM_CLAUDE_AUTH=login`, the default, or `api-key`), or the Anthropic Messages API through the `anthropic` SDK (`AUTOFORM_CLAUDE_AUTH=api`). The proving agents always need the CLI.
- The Python the analysed code needs (`AUTOFORM_PYTHON`, default the interpreter running autoform), with the code's own dependencies importable. The model stage runs the real functions.
- Optional: SemIf (`--judge semif`, see `judge.py`). `--judge auto` falls back to the heuristic judge when SemIf is not installed.

**The analysed code is executed.** The model, fuzz and check stages import the repository and call its functions and its tests in CPython with your user's permissions. The prover agents work inside the Lean checkout. Run untrusted repositories in a disposable environment with no credentials, as described in [SECURITY.md](../SECURITY.md). `--no-runtime` skips real executions in the check stage, but the model stage still runs the code to validate models.

Before any stage runs, the CLI checks the Lean project, `lake`, the `claude` CLI and the numeric options, and exits with status 2 on a problem. `--skip-preflight` turns this off.

## Commands

```sh
autoform autoformalize ./src MyLib                  # model path (Python)
autoform autoformalize https://github.com/o/r.git   # a remote repository (--ref, --subdir)
autoform autoformalize ./src MyLib --deep           # the deep Joern translation instead
autoform autoformalize ./src MyLib --deep-too       # both, and attempt L1
    [--functions f g] [--no-second] [--repairs N] [--no-prove] [--no-runtime]
    [--budget-usd X] [--domain-size N] [--parallel N] [--out DIR] [--no-resume]
    [--judge auto|semif|heuristic|replay:PATH|none] [--max-properties-per-function N]
    [--repair-rounds N] [--tests DIR ...] [--no-emit] [--emit-dir DIR] [--skip-preflight]
```

Exit status: 2 if the preflight failed or no translation was produced, 1 if there are potential bugs, else 0.

## Backends and budget

Every text call of every stage goes through `llm.ask` / `llm.ask_json` (`llm.py`), and is cached on disk by prompt hash, so rerunning one costs nothing whichever backend answered. `AUTOFORM_CLAUDE_AUTH` selects the backend:

```mermaid
flowchart LR
    A["llm.ask / ask_json<br/>disk cache by prompt hash"] --> L["login (default)<br/>claude -p, logged-in plan"]
    A --> K["api-key<br/>claude -p, ANTHROPIC_API_KEY"]
    A --> P["api<br/>Messages API via anthropic SDK"]
    A --> B["bedrock<br/>AnthropicBedrock client"]
    PA["proving agents:<br/>always the claude CLI"] -.-> L
    PA -.-> K
```

| value | calls | billed to | spend measured as |
|---|---|---|---|
| `login` (default) | headless Claude Code (`claude -p`) | the logged-in plan; `ANTHROPIC_API_KEY` is removed from the child environment | the CLI's own `total_cost_usd` |
| `api-key` | headless Claude Code | `ANTHROPIC_API_KEY`, for machines with no login such as CI | the CLI's own `total_cost_usd` |
| `api` | the Anthropic Messages API through the `anthropic` Python SDK (optional; `pip install "anthropic>=1,<2"` or the `[llm]` extra) | `ANTHROPIC_API_KEY` | the response usage (input, output, cache-write and cache-read tokens) times the price table `llm.PRICES`, kept in one place with its date `llm.PRICES_DATE`; a model without a row is refused before the call |
| `bedrock` | Claude on Amazon Bedrock through the `anthropic` SDK's `AnthropicBedrock` client (`pip install -e '.[bedrock]'`, which adds `boto3`) | your AWS account, through the standard credential chain (environment, shared profile, role) and `AWS_REGION` or `AWS_DEFAULT_REGION` | the response usage times Anthropic's list prices, matched by the Claude model name inside the Bedrock id: an estimate, not an AWS bill |

**`api`.** Model is `AUTOFORM_LLM_MODEL` or `llm.DEFAULT_API_MODEL` (`claude-opus-5-5`). It runs no tools: the model, describe and formalize stages are plain text calls and work unchanged; the proving agents (`prove`, `refine`, and the `autoform formalize --prover` path) run headless Claude Code with Lean access (`autoform.harness.prover.ClaudeCodeAgent`) and still need the `claude` CLI, billed under the same `ANTHROPIC_API_KEY`. The preflight errors when the SDK or the key is missing and warns when the CLI is, in which case those stages are recorded as failed and the report is still written. A tool-using call under `api` raises `LLMError` rather than pretending.

**`bedrock`.**

- AWS profile: `AUTOFORM_AWS_PROFILE` (else the standard `AWS_PROFILE`, else the default credential chain). A profile that neither the credentials nor the config file defines is refused before any call, and the proving agents' `claude` child is handed the same profile. An expired SSO login or missing credentials surfaces as a model error that names the fix (`aws sso login --profile <name>`); it is never retried.
- No default model, because Bedrock model ids differ by region and account: set `AUTOFORM_LLM_MODEL` to a model id or inference profile you have access to. A model whose id contains no name from `llm.PRICES` is refused before any call, so spend is never reported as zero.
- Like `api` it runs no tools; the proving agents run the `claude` CLI with `CLAUDE_CODE_USE_BEDROCK=1`, so they use the same account and region.
- Nothing here has been run against live Bedrock; the tests use a fake client.

**`--budget-usd`** is the spend cap for the whole run, resumed stages included (`run.json` carries the per-stage spend and the total). Each model stage receives what is left and stops at a function: no new function (describe: batch of functions; formalize: a function's properties; model: a function; prove: a statement) starts once the stage's measured spend plus the dearest unit it has paid for so far would cross the cap.

- What was not started is named in `budget.json` with the stage, the function (and property), the amount spent at that point and the estimate; the pipeline continues to the report, whose **Spent vs budget** section lists the budget, the spend per stage and every skip by name; each function lists its own.
- A function describe skipped is left out of `english.json`, so no later stage spends on it.
- Raising the budget on a rerun repeats the stages whose budget changed; their earlier calls are cache hits, so only the skipped functions are paid for.
- With a judge the budget is also allocated across properties by utility, as described under [Budget](#budget---budget-usd---max-properties-per-function).
- Accepted proofs are cached and re-checked by the kernel, not trusted.

## Limits

- The model path reads Python only. Other languages need `--deep`.
- Bounded checks cover a finite domain of Int/Nat/Bool/String arguments, and `Val` binders over the recorded sample inputs only (24 per function, spread across distinct receivers). A method's receivers come from the tests' calls on exactly its class plus generated states. If the tests only exercise subclasses, those are mostly empty objects, and a precondition such as "the key is in the cache" is then met by no point. Such statements are reported UNCHECKABLE (vacuous), never as holding. On cachetools, about 20% of the statements end up here.
- Methods are modelled for receivers of exactly their class; an inherited method is not re-modelled per subclass (a subclass method that calls it gets its source as context). Instances that hold other objects (linked nodes, locks, callables) have no encoding and their methods are UNTESTABLE or skipped. After an exception, the receiver's state is not compared.
- L0 is empirical. Only L1 connects a proof to the deep translation, and even that is only as faithful as the translator and the interpreter (see [`trust-model.md`](trust-model.md)).
- An L1 result covers only the argument shapes proved. A statement at any other shape stays at L0.
