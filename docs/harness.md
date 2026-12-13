# The formalization harness (`autoform formalize`)

A counterexample-guided, neural-symbolic specification synthesis and verification loop built on the Core interpreter. It turns a translated module into machine-checked claims, each carrying scope, property, assumptions, evidence, status and provenance.

```mermaid
flowchart LR
    A["Core AST"] --> B["CPIR"] --> C["evidence"]
    C --> D["generators<br/>(propose)"]
    D --> E["critic<br/>(reject)"]
    E --> F["JUDGE<br/>(select, route)"]
    F --> G["obligation compiler<br/>(claim to Lean)"]
    G --> H["Lean kernel<br/>(certify)"]
    H --> I["witness"]
    I --> J["JUDGE<br/>(classify)"]
    J --> K["repairs"]
    K --> L["JUDGE<br/>(rank)"]
    L --> F
```

**Invariant.** Generators and the judge may *propose* and *rank* hypotheses. Only deterministic machinery certifies them: the Lean kernel and the structural CPIR check. No status in any report is produced by a model.

| Role | Question | Component | Trusted? |
|---|---|---|---|
| Generator | What might be true? | `generator.py`: templates; optional Claude (`--generators template,llm`) | No |
| Judge | Which hypothesis is intended, useful, worth proving? What does a counterexample mean? Which repair? | `judge.py`: [SemIf (OpenJev)](https://github.com/TheoLeeCJ/SemIf-OpenJev) typed decisions | No |
| Verifier | Is it true under the model? | `verifier.py`: Lean kernel over `runFunc`; structural must-precede | Yes (TCB) |

## Running it

The module must already be translated (`autoform source`), so `Autoform/Generated/<Module>.lean` and `ast-<Module>.json` exist.

```sh
autoform formalize PipelineSecurityVulnerable --source path/to/source          # SemIf judge
autoform formalize PipelineC --source examples/source/c --function add --judge heuristic
autoform formalize diff old/report.json new/report.json                         # CI: exit 1 if a proof was lost
autoform formalize bench fit-temperature out/*/jevbench.jsonl --out temps.json
```

Same commands work as `python -m autoform.harness …`.

| Command | Exit |
|---|---|
| `autoform formalize` | `0` no findings; `1` a finding or, with `--baseline report.json`, a proof was lost; `2` handled error (e.g. stale module or missing AST) |
| `diff` | `1` if a claim was lost |

Output goes to `artifacts/harness/<Module>/`:

| File | Content |
|---|---|
| `report.md` / `report.json` | Repository summary, findings, the human-review queue, a card for every claim |
| `certificates.json` | One certificate per kernel verdict: semantics hash, model hash, environment hash, assumptions, theorem names, artifact hash, quantification scope |
| `ledger.json` | The assumption graph; each assumption lists the claims that depend on it |
| `decisions.jsonl` | Every judge decision: state, question, options, logits, choice, downstream outcome |
| `jevbench.jsonl` | The same decisions, labeled by what verification later showed (Formalization-JEVBench) |
| `cpir.json`, `entities.json` | The canonical program IR and its deterministic entity table |
| `lean/*.lean` | The exact obligation and witness files the kernel checked |

A stale build is refused: `lake build Autoform.Generated.<M> --no-build` must succeed. Pass `--build` to rebuild the one module. A stale `.olean` can encode an older interpreter, and silently checking against it would be unsound.

## The judge: SemIf / OpenJev

SemIf reads option probabilities directly from a frozen model's next-token logits: a state, a criterion and 2–16 typed options go in; one probability per option comes out, with no generated text. The harness runs it in its own interpreter as a long-lived worker (`semif_worker.py`, JSON lines over stdio), so torch and MLX never enter autoform's process.

Setup (Apple silicon uses the MLX backend; elsewhere, Torch):

```sh
git clone https://github.com/TheoLeeCJ/SemIf-OpenJev ~/semif
cd ~/semif && python3.11 -m venv .venv && .venv/bin/pip install -e '.[mlx]'   # or '.[test]' on CUDA
```

| Variable | Default |
|---|---|
| `AUTOFORM_SEMIF_PYTHON` | `~/semif/.venv/bin/python` |
| `AUTOFORM_SEMIF_MODEL` / `AUTOFORM_SEMIF_REVISION` | `Qwen/Qwen3.5-4B` @ `851bf6e8…` (SemIf's pinned baseline, about 9 GB) |
| `AUTOFORM_SEMIF_BITS` | unset (bf16); `8` or `4` quantize in memory |

### Typed decisions

"Gate" = deterministic facts narrow the options before the judge sees them. When one option is left the decision is *forced*: logged with `backend: forced`, model not consulted.

```mermaid
flowchart TD
    P["PROPERTY_JUDGMENT"] --> PS["PROPERTY_SELECTION"]
    PS --> I["INTENT_SELECTION"]
    I --> B["BACKEND_SELECTION"]
    B --> V["kernel verdict"]
    V -->|"REFUTED"| CC["COUNTEREXAMPLE_CLASSIFICATION"]
    CC -->|"MISSING_PRECONDITION"| PR["PRECONDITION_SELECTION"]
    CC --> RS["REPAIR_SELECTION"]
    PR --> RS
    RS --> AA["ASSUMPTION_ACCEPTABILITY"]
    V -->|"MODEL_INCOMPLETE / INCONSISTENT_MODEL"| MD["MODEL_DEFECT_CLASSIFICATION"]
    V -->|"established"| PV["PROOF_VALUE_JUDGMENT"]
```

*Order follows the "When" column below.*

| Task | When | Options | Deterministic gate |
|---|---|---|---|
| `PROPERTY_JUDGMENT` | every accepted candidate | USEFUL_PROPERTY, SECURITY_RELEVANT, TRIVIAL, UNSUPPORTED_BY_EVIDENCE, TOO_STRONG, TOO_WEAK, LIKELY_VACUOUS | Critic already removed invalid, tautological, contradictory, vacuous and duplicate claims |
| `PROPERTY_SELECTION` | per function | the candidates (listwise; chunks of 16, renormalized) | — |
| `INTENT_SELECTION` | per group of rival claims | mutually exclusive candidates | Rivalry is computed, not guessed: rivals when no function satisfies both |
| `BACKEND_SELECTION` | per selected claim | backends able to express the claim | Forced when only one is feasible |
| `COUNTEREXAMPLE_CLASSIFICATION` | per REFUTED claim | REAL_BUG, BAD_SPEC, MISSING_PRECONDITION, INCOMPLETE_MODEL, ENVIRONMENT_MISMATCH, ABSTRACTION_ARTIFACT | hole or out-of-fuel ⇒ INCOMPLETE_MODEL; native run disagrees with model ⇒ INCOMPLETE_MODEL; `ub:` hole ⇒ {REAL_BUG, MISSING_PRECONDITION}; result of another sort ⇒ BAD_SPEC; ENVIRONMENT_MISMATCH only if the function has an unresolved callee; ABSTRACTION_ARTIFACT only if native replay did not run; a rival of the chosen intent cannot be REAL_BUG |
| `PRECONDITION_SELECTION` | class MISSING_PRECONDITION and ≥ 2 precondition repairs | the precondition repairs only (listwise) | Preconditions come from code guards, divisors and operand widths, never from witness constants |
| `REPAIR_SELECTION` | per classified counterexample that is not REAL_BUG or INCOMPLETE_MODEL | REJECT, weakenings, *the* selected precondition (or every precondition, if PRECONDITION_SELECTION did not run), ALLOW_EXCEPTIONS, environment assumptions | Complexity may grow by at most δ = 12 |
| `ASSUMPTION_ACCEPTABILITY` | the chosen repair adds a prose assumption | ACCEPTABLE, UNACCEPTABLE, NEEDS_HUMAN_REVIEW | — |
| `MODEL_DEFECT_CLASSIFICATION` | status MODEL_INCOMPLETE or INCONSISTENT_MODEL (a hole/out-of-fuel witness, a counterexample classified INCOMPLETE_MODEL, a structural check over untranslated code, or evaluator/kernel disagreement) | UNMODELED_CONSTRUCT, FUEL_BOUND, SEMANTICS_MISMATCH, EXTERNAL_UNMODELED, FRONTEND_MISTRANSLATION, EVALUATOR_KERNEL_DISAGREEMENT | INCONSISTENT_MODEL ⇒ EVALUATOR_KERNEL_DISAGREEMENT (forced); out-of-fuel ⇒ FUEL_BOUND (forced); a named hole ⇒ {UNMODELED_CONSTRUCT, FRONTEND_MISTRANSLATION}, except a `call:<g>` hole naming an external the environment does not model ⇒ {EXTERNAL_UNMODELED, FRONTEND_MISTRANSLATION}; native disagreement ⇒ {SEMANTICS_MISMATCH, FRONTEND_MISTRANSLATION} (+ EXTERNAL_UNMODELED if one is reached); otherwise SEMANTICS_MISMATCH is offered only if native replay did not agree |
| `PROOF_VALUE_JUDGMENT` | every selected PROVED / BOUNDED_PROVED / ASSUMPTION_DEPENDENT claim | HIGH_VALUE, ROUTINE, TRIVIAL_IN_HINDSIGHT, WEAKER_THAN_INTENDED | Asked with the interface view (no body), like intent questions. Reported next to the three confidence scores; never changes a status |

**Classes are not statuses.** COUNTEREXAMPLE_CLASSIFICATION and MODEL_DEFECT_CLASSIFICATION are the judge's *readings*. The verifier status `MODEL_INCOMPLETE` is set by deterministic code only: a witness whose model outcome is a hole or out-of-fuel, or a counterexample classified INCOMPLETE_MODEL (usually forced by the gates). The judge class INCOMPLETE_MODEL is the reading; `MODEL_INCOMPLETE` is the resulting status. Every model defect goes to the human-review queue (`kind: model defect`) with its class and whether the verifier facts forced it.

Two design points came from running it:

* **Intent questions are asked without the implementation.** Shown `return True`, the judge rates "result is always true" as the intended contract (it matches the code). Claim judgment, selection and intent therefore see name, signature, documentation, tests and callers. Counterexample classification, which must weigh code against claim, sees the body. PROOF_VALUE_JUDGMENT is asked the interface way too: shown the body, "result is always true" looks like a valuable proof of `return True`.
* **A finding needs support for the intent** (§31 cross-validation). A counterexample judged REAL_BUG is a finding only if the claim has an independent evidence source (test, documentation, assertion, guard, caller), or is, or is implied by, the judge's chosen intent with probability at least 0.8. Otherwise it is a *suspected bug* in the human-review queue.

### JEVBench labels

`jevbench.jsonl` labels a decision only where verification settles it (label kinds: `single`, `acceptable`, `negative`; everything else is `unlabeled` with a reason):

| Task | Verifier-derived label |
|---|---|
| `PROPERTY_JUDGMENT` | established ⇒ {USEFUL_PROPERTY, SECURITY_RELEVANT}; refuted ⇒ by counterexample class |
| `COUNTEREXAMPLE_CLASSIFICATION`, `REPAIR_SELECTION` | the implied repair was established (right) or refuted again (wrong) |
| `PRECONDITION_SELECTION` | the same, but only if REPAIR_SELECTION then chose that precondition; otherwise it was never verified |
| `BACKEND_SELECTION` | the backend reached PROVED/BOUNDED_PROVED/REFUTED |
| `ASSUMPTION_ACCEPTABILITY` | repaired claim refuted again ⇒ ACCEPTABLE was wrong; repaired claim established while an assumption-free sibling (another repair of the same claim, or the same claim without the assumption) is also established ⇒ UNACCEPTABLE (unnecessary) |
| `PROPERTY_SELECTION`, `INTENT_SELECTION`, `MODEL_DEFECT_CLASSIFICATION`, `PROOF_VALUE_JUDGMENT` | unlabeled: intent, value, and interpreter-vs-front-end blame are not settled by a verification run |

| Flag | Behaviour |
|---|---|
| `--judge heuristic` | Deterministic priors each task computes anyway; reproducible, no model, noticeably worse at intent |
| `--judge replay:decisions.jsonl` | Replays recorded scores for audits and tests |

SemIf's scores are uncalibrated. `bench fit-temperature` fits one temperature per task on verifier-labeled rows; this changes probabilities, never the argmax.

## Claims

JSON in a small typed grammar (`claims.py`):

| Part | Members |
|---|---|
| Terms | `{"param": V_id}`, `{"result": true}`, literals, `ADD SUB MUL NEG LEN` |
| Formulas | comparisons, `AND OR NOT IMPLIES IFF`, outcomes `RETURNS THROWS TERMINATES`, structural `CALLS NOT_CALLS BEFORE WRITES NO_WRITE` |
| Unsupported | The design's temporal, taint and resource predicates (`ALWAYS EVENTUALLY UNTIL FLOWS_TO NO_FLOW OWNED BALANCED …`) parse and type-check, but no available backend expresses them: reported as UNSUPPORTED |

A claim may name only entities CPIR assigned (`F_0003`, `V_0002`), so a hallucinated identifier is a validation error. Claim ids hash qualified *names*, not positional ids, so a claim keeps its id across commits and the diff can match it.

## Verification

Claims are compiled to Lean in chunks of 24. Each chunk runs twice (second run proves the witness).

```mermaid
flowchart TD
    C["claim chunk"] --> U["1. Universal attempt<br/>af_eval + simp/decide/omega"]
    U -->|"closes"| PR["PROVED"]
    U -->|"open"| BD["2. Bounded proof<br/>decide +kernel, finite domain"]
    BD -->|"closes"| BP["BOUNDED_PROVED"]
    BD -->|"open"| W["3. Witness<br/>compiled #eval search"]
    W -->|"kernel: chk w = false"| RF["REFUTED + certificate"]
    W -->|"eval and kernel disagree"| IM["INCONSISTENT_MODEL"]
    W -->|"hole / outOfFuel"| MI["MODEL_INCOMPLETE"]
```

*Edges from `verifier.py` as described below; step order is the doc's.*

1. **Universal attempt.** `af_eval` (emitted into the obligation file) head-normalizes every `runFunc …` by unfolding and iota-reduction, then closes the goal with `simp`/`decide`/`omega`. The rewrite is a `change`, so the kernel re-checks it by definitional equality. `--deep-proofs` uses the full `portfolio` instead (slow). Result: **PROVED**.
2. **Bounded proof.** `decide +kernel` over an explicit finite domain: small values, program literals, and the bounds of each parameter's declared integer type (a `u8` never receives −2). Result: **BOUNDED_PROVED** over that domain, never "proved".
3. **Witness.** A compiled `#eval` searches the domain for a failing point. That is only a *candidate*: the second run proves `chk w = false` by `decide +kernel`. Result: **REFUTED** with a kernel certificate. If compiled evaluation and the kernel disagree: **INCONSISTENT_MODEL**.

- Every accepted theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
- Witnesses whose model outcome is `hole` or `outOfFuel` get **MODEL_INCOMPLETE** (and a MODEL_DEFECT_CLASSIFICATION).
- Holes labeled `ub:` are the C interpreter's explicit undefined behavior (signed overflow, out-of-range shift count). They stay **REFUTED** and are classified like any other defect.
- For top-level Python functions the witness is replayed natively; agreement or disagreement with the model is recorded.
- The capability matrix (`verifier.BACKENDS`) lists Z3, CHC, CBMC, angr and a model checker with `available: false` and a reason. Routing never sends a claim to them; wiring one in means giving it a lowering and a certificate story, not just a solver call.

## Confidence

| Score | Source |
|---|---|
| `intent_confidence` | judge and evidence |
| `model_confidence` | block coverage × external-summary coverage × native agreement |
| `proof_confidence` | kernel status |

A kernel proof of a claim nobody intended shows high proof confidence next to low intent confidence; the report prints both. Next to them the card shows the judge's PROOF_VALUE_JUDGMENT for established claims: a ranking, not a score, never feeding a status.

## Limits

* **Soundness contract.** `Proof(c) ⇒ Semantics_M(P) ⊨ c` for the Core interpreter M at this build. The unmodified trust story of [trust-model.md](trust-model.md) applies.
* **Coverage.** Universal proofs close when symbolic evaluation reaches a closed form. Branching on symbolic inputs usually leaves a case split the ladder does not close, so those claims end BOUNDED_PROVED.
* **`BEFORE` is call order.** A check whose result is ignored still "precedes". A result-guarded predicate needs dataflow and is not implemented.
* **Environment.** Filesystem, network, time, randomness, databases and concurrency are not modeled. Execution is assumed single-threaded (`A_SINGLE_THREADED`), and any unresolved callee is UNSUPPORTED unless `--environment` declares a summary:

  ```json
  {"externals": [{"name": "verify_ed25519", "semantics": "UNINTERPRETED", "trust_class": "assumed"}]}
  ```
* **The LLM generator** (`--generators llm`) calls Claude with structured output and validates every candidate. It always uses the Messages API through the `anthropic` SDK (`AUTOFORM_CLAUDE_AUTH` does not select its backend; `AUTOFORM_LLM_ALLOWED_BACKENDS` must allow `api`), with the model in `AUTOFORM_GENERATOR_MODEL` (default `claude-opus-5`). If the SDK or policy makes it unavailable, the run notes that and continues without it. Its output is subject to the same critic and judge. Optional; the default generator is deterministic.
* **Judge quality is model quality.** The zero-shot 4B baseline separates intended readings well when names carry intent (see the example below), and weakly when they do not. `jevbench.jsonl` is the training signal for doing better.

## Example (snapshot, 2026-09-25, uncommitted work on `d8aec57`)

The PipelineSecurity fixtures run with the SemIf judge (Qwen3.5-4B, MLX, bf16). The vulnerable `authorize` body is `return True`. Among eight mutually exclusive readings the judge picks `result ↔ owner = caller` as the intent (p ≈ 0.90). Lean refutes it at `owner=-2, caller=-1`, native Python agrees, and it is reported as a finding. On the fixed module the same claim is BOUNDED_PROVED and there are no findings. The diff from fixed to vulnerable reports both owner-only claims as lost and exits 1:

```sh
autoform formalize diff artifacts/harness/Fixed/report.json artifacts/harness/Vulnerable/report.json
```

To regenerate, run the commands above. The numbers move with the judge model, the templates and the interpreter.

## The prover agent (`--prover claude`, `autoform formalize prove`)

A Gauss-style loop: an autonomous agent (headless Claude Code, on the logged-in plan) gets one theorem, the file text before it and a natural-language blueprint, and works with a Lean runtime (`lake env lean`) until the file checks. Its answer is never trusted.

```mermaid
flowchart LR
    J["job: theorem,<br/>prefix, blueprint"] --> A["agent<br/>(./check.sh, Read, Edit,<br/>Write, Grep, Glob)"]
    A --> S["splice proof under<br/>ORIGINAL statement"]
    S --> T["token screen:<br/>no sorry, admit, native_decide ..."]
    T --> R["re-elaborate from scratch"]
    R --> X["#print axioms:<br/>propext, Classical.choice,<br/>Quot.sound only"]
    X --> OK["accepted: PROVED"]
```

* The returned proof (and any helper lemmas) is spliced under the **original** statement recovered from the job, so editing the statement proves nothing.
* `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` and `extern` are refused before Lean runs.
* The file is re-elaborated from scratch and `#print axioms` must list only `propext`, `Classical.choice` and `Quot.sound`.

Confinement and bookkeeping (defence in depth; the kernel check above is the trust argument):

* The agent's only tools are `./check.sh` (runs `lake env lean` from the Lean root, only on files in its job directory, refusing files that `#eval`/`run_cmd`/touch `IO.Process`), Read, Edit, Write, Grep and Glob.
* The Lean root's status and dirty-file contents are snapshotted around every agent run. A changed Lean input (`*.lean`, `lakefile.*`, `lean-toolchain`, `lake-manifest.json`) is rolled back, its changed content saved under `<job>.attempt<N>.rolled-back/`, and the attempt rejected. Other tracked files cannot change a proof and are never touched, so concurrent edits to the checkout survive a run. They are listed as `other_changed` in the transcript.
* A timed-out agent is killed with its process group.
* The forbidden-token screen ignores comments and string literals (and also refuses `#eval`, `run_tac`, `elab`, `macro`, `unsafe`, `debug.*` options); the statement/proof split is bracket-, comment- and `let`-aware.
* Accepted proofs are cached by sha256(prefix, statement, lean-toolchain, lake-manifest); a hit is re-checked, never trusted (`--cache`, `--no-cache`).
* `--budget-usd` caps total spend; every exchange is saved in the job directory.

In `formalize`, `--prover claude` sends every selected claim that ended BOUNDED_PROVED or UNKNOWN without a witness to the agent; an accepted proof upgrades it to PROVED (the certificate is the re-checked file). `autoform formalize prove FILE.lean [--theorem N]` fills `sorry`s, or re-proves named theorems (e.g. those a corpus re-land broke), and writes back only accepted proofs. First result (2026-09-26): the owner-only property of `PipelineSecurityScoped.authorize`, which the tactic ladder only bounded, proved for all integers in 70 s.
