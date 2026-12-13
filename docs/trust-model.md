# The trust model

What this system claims, on what basis, and what it does not claim.

The deliverable is not "your codebase is verified." It is a machine-generated statement of
*what is proved, about what model, under what assumptions*, such that a reader can locate
the trust boundary. That artefact is the trust ledger (`ledger-<Module>.json`,
`Autoform/Ledger.lean`) and the assurance case (`sacm-<Module>.json`, `scripts/sacm.py`).

---

## 1. The rule everything else follows from

> **A check that shares an assumption with the thing it checks will flatter it.**

This is the observed failure mode of this project, four separate times:

* A **coverage** metric computed by folding over an AST cannot see what the interpreter
  does with that AST. Static hole-freedom was corrected downward twice — once for
  synthetic front-end wrappers counted as real functions, once because an untranslated
  callee is, in the AST, indistinguishable from a translated one.
* A **dependency-vacuity** check (`#audit_depends`) cannot see whether a theorem
  *constrains* what it mentions. The mutation gate scored a soundness theorem WEAK because
  the relation's side conditions were stated in terms of the very function being mutated,
  so a mutation changed both sides of the equation.
* A **translated specification** cannot see that the translation destroyed its content.
  Python determinism tests (`f(x) == f(x)`) transliterated into Lean become `rfl`, because
  purity makes them contentless. Spec *translation* is not spec *preservation*.
* An **oracle reading a stale cache** shares the *previous* artefact's assumptions, which
  is worse than having no oracle: it produced ten confident, specific, wrong divergences
  before being noticed.

The defence is an oracle that does not share the artefact's assumptions. For semantics that
is the real runtime; for specifications it is mutation; for coverage it is execution; for
proofs it is an independent kernel replay. Any number reported without one should be read as
an upper bound.

## 2. The four oracles

They are not redundant. Each sees a class of failure the others are structurally blind to.

### 2.1 Differential testing — catches *semantics that disagree with reality*

`scripts/differential.py`. Runs the repository's own test suite under a `sys.settrace`
hook, recording `(function, receiver, args, outcome)` for every call landing in a
translated function, then replays exactly those tuples against the Lean interpreter and
compares structured values and exceptions.

It covers a blind spot of every other oracle: a proof about a semantics that does not match
the runtime is about the wrong `eval`, and no amount of proving surfaces that. Each of the
following was found here rather than by inspection:

* Floored vs truncated `%` and `/` — which had silently mistranslated every C and Java
  program, and which is why the semantics is now dialect-parameterized.
* Short-circuit evaluation: `b != 0 and a % b == 0` divided anyway. This had been
  conservative (a hole) until exceptions were added, at which point it became an actively
  wrong answer. Fidelity work makes other fidelity bugs findable; the gaps are not
  independent.
* Python private name mangling (`__x` → `_Cls__x` inside a class body): a silently wrong
  field read returning `unit`.

**Other runtimes.** The same script has backends for Node (JavaScript, and TypeScript
through `--experimental-strip-types`), the JVM (Java; Kotlin through a compiled
`@JvmStatic` thunk) and Go, selected by file extension or `--language`. They do less
than the CPython tracer and the report says so in its `measurement_basis`: there is no
test suite to trace, so each backend calls the corpus's own module-scope / static /
package-level functions on a fixed, per-type argument pool, skips and COUNTS every
signature it cannot encode (receivers, objects, promises, multi-value returns), and
records `runtime_version`. What such a run establishes is that Core agrees with the
runtime on those calls; what it does not establish is anything about the calls it
skipped, which is why `backend_skipped_total` sits beside `agree` in the report. As of
this writing each backend has been executed end to end only on the in-repo fixtures
(`tests/test_differential_backends.py`), not on the language corpora in
`docs/languages.md`.

Three discipline rules the oracle operates under:

* **Outcomes are three-valued, never two**: agree / diverge / INCONCLUSIVE. A case that
  was not actually compared is never reported as passing.
* **The oracle establishes it is reading the current artefact before it reports
  anything** — it `lake build`s the generated module first. That check belongs in the
  oracle, not in the caller.
* **An oracle must never report a disagreement it caused itself.** Receiver addresses are
  computed Lean-side and verified before comparison; representability of encoded values is
  checked recursively and fatally, so an unencodable nested value refuses the case rather
  than surfacing as a divergence. Fault injection confirms the guards fire.

The corresponding failure mode is fixing the *measurement* to match a broken artefact.
Exposing unmangled field aliases in the value encoder would have made the numbers agree
while leaving the transpiler wrong. Stricter refusal means more of the remaining agreements
carry information.

**Incremental runs.** The expensive half of the oracle is the Lean evaluation, and on a
one-function change it was answering questions whose inputs had not moved. The oracle
therefore keeps a per-function verdict store under `.autoform-work/oracle/<Module>/`
(`scripts/oracle_cache.py`). A stored verdict is replayed only when every input it was
computed from is byte-identical: the function's AST record and its rendered Lean
definition; the same for every function it can reach by name, by dispatch on its own
class and base classes, or through the classes of the objects in its cases (closed
transitively, over-approximated on purpose); the module bodies and the rest of the
rendered module; `Autoform/Lang/Core`; the renderer, the harness and the toolchain;
the runtime's version; and the exact cases recorded by *this* run. The test suite is
still traced every time -- the cases are part of the key, not something the cache
assumes. A replayed verdict is never counted as a comparison: the summary reads
`N COMPARED now, M cached from <timestamp>`, `coverage.by_status` says
`compared: cached from <timestamp>`, and every replayed observation carries
`cached_from`. A verdict is stored only when the interpreter answered the case against
artifacts that held still (never from a mutant module or a tree that moved mid-run).
`--no-cache` re-compares everything; the CI step that checks the oracle is alive passes
it, so a warm cache can never stand in for a run.

### 2.2 The mutation gate — catches *specifications that constrain nothing*

`scripts/mutate.py`. Injects a bug into the implementation, rebuilds, and asks whether the
theorem still proves. Mutant killed → the theorem has teeth. Mutant survived → the theorem
is vacuous with respect to that bug, and is scored a **failure**, not a success.

This is the *sufficient* anti-vacuity test. `#audit_depends` (dependency vacuity) is
*necessary but not sufficient*: a theorem can mention a definition and still say nothing
about it. Cheap check first, expensive check second.

For generated modules the gate mutates `Autoform/Generated/<M>.lean` — the actual
transpiler output — and rebuilds `Autoform/Specs/<M>Spec.lean`, so the file mutated is the
subject of the theorems. Stating specifications about generated code by import rather than
by copying terms into the spec file is what makes this possible.

The gate credits a kill only when a build diagnostic identifies that theorem. It uses
full file paths, including when the generated model and proof share a basename. A broken
implementation is an invalid mutant; a timeout, dependency error or unattributed failure
is inconclusive. Neither counts as a kill. Inconclusive checks and a failed restoration
build prevent the gate from passing. Timed-out compiler process groups are terminated
before restoration so they cannot keep writing stale build artifacts.

#### Ranking the survivors (`--rank-survivors`, `--rank-existing`)

A flat list of survivors treats a deleted docstring and a deleted guard alike. The ranking
borrows from Ben-David and Kupferman, *A framework for ranking vacuity results*: a vacuity
result is more alarming the more likely the mutated specification is to hold on a random
computation. Here, for each surviving mutant (once per distinct mutant, with the theorems it
survived listed), the interpreter runs the original function and the mutated function on the
same inputs from a stated domain, and the report gives `difference_rate`: the fraction of
decided inputs on which the result or the final heap differs. Survivors are listed lowest
rate first. A rate of 0 over the domain is marked `equivalent-looking`.

    scripts/mutate.py <generated.lean> <module> --spec-file ... --rank-survivors \
        --rank-domain CASES.json [--rank-max-samples 200] [--rank-timeout 600]
    scripts/mutate.py <generated.lean> <module> --rank-existing mutation.json \
        --rank-domain CASES.json --json ranked.json      # no build, no mutation

The domain is whatever case files are named: `scripts/differential.py` records
(`{name, heap, self, args}`; the `runtime_cases` of a `conformance.json` qualify). Each
survivor's `domain`, `sample` (cases available, cap, run, decided, differing, hole,
no-answer) and `difference_rate` go into `mutation.json` next to its record, plus a
top-level `survivor_ranking` with the cap, wall-time cap and fuel. It is opt-in, capped
(cases per survivor, total wall time) and never silent: a survivor with no case in the
domain, a case that reaches a model hole, a Lean error or a timeout is listed by name with
`difference_rate: null` and the reason, and a theorem whose verdict is `UNTESTED` is listed
as having nothing to rank.

What the rank means: how much of the domain the mutant is distinguishable on. A low rate
says a theorem that missed the mutant was asked to see something almost nobody sees; a
high rate says the mutant is a visible change that no theorem pins, which is the more
usual meaning of "untested corner". What it does not mean: it is not a probability over
all inputs (the domain is finite, usually small, and a recorded domain is only what the
oracle could encode); `equivalent-looking` over a domain is not a proof of equivalence;
and it changes no verdict, score or exit code. Where a domain is hand-made rather than
recorded, the case file says so in its `note`.

Run on the cachetools gate (2026-10-10; the tracked record is
`tests/fixtures/vacuity/ranking-cachetools-2026-10-10.json`): the three distinct surviving
mutants (the five survivor lines of the score are those three, two of them counted under two
theorems each) are all `equivalent-looking` over their domains: 0 of 16 inputs differ for
each docstring deletion (`Cache.maxsize`, `Cache.currsize`; hand-made domain, 16
`(maxsize, currsize)` receivers), and 0 of 5 for `_none`'s `.ret .unit` becoming
`.expr .unit` (the 5 recorded oracle cases). The two `UNTESTED` theorems have nothing to
rank. A control (swapping the field read by `maxsize`) differs on 13 of the same 16.

### 2.3 Axiom sweep + `leanchecker --fresh` — catches *unsound proofs*

`scripts/audit_all.py`, three independent checks:

Before these checks, the audit builds its root module from the current sources and asks
Lean which compiled imports it actually resolves. It hashes the project sources, build
configuration, compiled import files (including optional proof-body parts), and any
`--evidence` reports. Changes during replay invalidate the result. The automatic pipeline
binds its source observations, specification and mutation reports to this snapshot.

1. **Axiom sweep** — every declaration in the built library is asked what it stands on via
   `Lean.collectAxioms`. `sorryAx` means "not proved at all"; `Lean.ofReduceBool` /
   `ofReduceNat` mean "the Lean compiler was trusted". Either is a trusted-code leak.
   A failed sweep command, project-declared axioms and nonstandard assumptions also fail
   the audit, even if the command emitted a JSON payload.
2. **Source sweep** — greps for the escape hatches that do not appear as axioms: `sorry`,
   `sorryAx`, `partial`, `unsafe`, `native_decide`, `@[implemented_by]`, `axiom`,
   `@[extern]`. Comments and docstrings are stripped first, so prose *about* `sorry` is not
   reported as one. The trusted semantics (`Autoform/Lang/Core` and `Autoform/Lang/PCode`)
   is claimed to be free of all of these; this verifies the claim. Outside the demonstration
   files, only `sorry` and `native_decide` fail the build on their own; any finding under
   the trusted semantics fails it too.
3. **Kernel re-verification** — `leanchecker` replays the compiled `.olean`s through the
   kernel from an empty environment.

Four facts about check 3:

* `leanchecker` **ships with the Lean toolchain** (v4.28.0+). The standalone `lean4checker`
  is deprecated; there is nothing to install and no Homebrew formula.
* **`--fresh` is mandatory.** Without it the checker can silently no-op on a module that has
  only imports and no declarations of its own — the shape of `Autoform.lean`. The naive
  invocation produces a VERIFIED result that checked nothing. The audit records which mode
  ran, because the two are not equally strong.
* **The record is keyed `lean4checker`.** `audit.json` stores the `leanchecker` result under
  the key `lean4checker` (`scripts/audit_all.py`, `report["lean4checker"]`), a name kept from
  the standalone tool; `scripts/sacm.py` reads that key for `G5`/`G5.1`.
* **A missing checker is UNVERIFIED, never a pass**, and `--strict` (which CI uses) turns
  that, and a replay skipped by `--skip-lean`, into a build failure.

That the checker rejects bad input has been demonstrated twice rather than assumed: by
installing a bogus declaration with `Environment.addDeclCore (doCheck := false)`, and by
tampering with a copy of this project's own build tree. Both are rejected; the untampered
control passes. "Exit 0" is also the shape a no-op takes, so a green result from an
unexercised checker establishes nothing.

`guarantee.json` additionally requires the named conformance theorems to occur in the
audited root module, checks the generation-input hashes, and rechecks the artifact
snapshot before publishing claims. Changed or missing evidence withholds the guarantee.
These hashes detect stale or altered artifacts under a trusted runner; they are not a
signature authenticating a report supplied by an adversary. Repository acquisition,
builds and native execution still require a restricted environment for untrusted code.

### 2.4 Execution — catches *coverage claims that static analysis flatters*

`scripts/core_oracle.py`. The ledger's hole-free / call-closed / dynamic-hole-risk figures
are all computed by static analysis of the same AST they describe. This oracle does not
analyse: it runs every function in the claimed core through the interpreter over many
inputs and reports which ones actually never hole.

Static hole-freedom has already been corrected downward twice, and the ledger's own
`dynamic-hole risk` count is the static analysis admitting there are constructs it cannot
adjudicate. There is no argument that call-closure was the last correction.

Its discipline mirrors the differential harness: a function nothing exercised is
INCONCLUSIVE, never verified; `outOfFuel` is its own bucket because fuel exhaustion proves
nothing in either direction; and it rebuilds before reporting.

A fifth source of findings was not planned as an oracle: **proof itself catches operations
that were never given a specification.** Unary minus kept returning mathematical negation
after `Numeric.lean` was wired into binary operators, so `-INT_MIN` evaluated to a value
that does not exist in a 32-bit integer. No differential test negated `INT_MIN`; the
refinement layer found it, because stating `applyUnop_int_neg` as an unconditional `rfl`
made the unconditionality visibly wrong.

## 3. The assurance case: G1–G5

`scripts/sacm.py` emits a SACM (OMG *Structured Assurance Case Metamodel* v2.1) profile —
the model is not ours, only the domain-specific evidence types and their combination rules
are. `docs/ledger-schema.md` specifies the node vocabulary.

The argument decomposes the top claim over the four independent ways the pipeline can be
wrong:

| Goal | Claim | Evidence | Kind |
|---|---|---|---|
| **G1** | The module behaves as specified. | roll-up of G2–G5, additionally capped at `UNSUPPORTED` by any hole occurrence and at `WEAK` while G2 is `TEST` evidence | — |
| **G2** | Faithfulness: the Lean semantics agrees with the real runtime on this module. | `conformance.json` | TEST |
| **G3** | Coverage: the module is translated without holes. Split into **G3.1** (the call-closed verifiable core) and **G3.2** (the claim people read G3.1 as making — that these functions do not hole at runtime), the latter answerable only by execution. A **G3.3** (closure by contract) is added when the ledger reports contract-closed functions. | `ast-*.json`, `ledger-*.json`, `core-oracle.json` | STATIC / TEST |
| **G4** | Adequacy: the specifications are non-vacuous — they constrain the behaviour they appear to. | `mutation.json` | TEST |
| **G5** | Validity: all theorems are kernel-checked and depend on no unsound axiom. **G5.1** narrows this to what the repo-wide sweep earns. | `audit.json` | PROOF |

Two structural rules keep the roll-up honest:

* **Evidence kind is tracked separately from strength** (`PROOF` / `TEST` / `STATIC`). A
  claim discharged by kernel-checked proof and one discharged by a hundred passing test
  cases are not the same assertion even when both meet threshold. The ledger's
  `NOT PROVED : transpiler faithfulness` line exists to prevent test evidence being read as
  proof.
* **Population-quantified claims are capped by coverage.** "Zero divergences" over cases
  touching a minority of the module's functions says nothing about the rest, yet the earlier
  rule flipped the claim to SUPPORTED. Support is now bounded by the fraction of the subject
  the evidence exercised — and the preferred fix is to *narrow the claim*, not to weaken its
  status, because weakening the status of an over-broad claim leaves a false claim on the
  page.

Evidence that cannot be attributed to its subject cannot fully support a claim about that
subject. This rule has fired three times: on an untagged `conformance.json`, on a mutation
run whose subject was a different module, and on the repo-wide axiom sweep.

## 4. The five statuses

| Status | Meaning |
|---|---|
| `SUPPORTED` | Threshold met, no unaddressed defeater. |
| `WEAK` | Threshold met, but a defeater is unaddressed or the evidence is not attributable to this subject. |
| `UNSUPPORTED` | **We checked, and the evidence does not reach the threshold.** |
| `DEFEATED` | We checked, and the evidence *contradicts* the claim. |
| `UNDEVELOPED` | **We never checked.** No evidence is cited at all — GSN's undeveloped-goal diamond. |

`UNSUPPORTED` and `UNDEVELOPED` are distinct: "we looked and it is not established" and
"nobody has looked" are different epistemic states, and collapsing them in either direction
makes the assurance case decoration. The combination rule is conjunctive (an argument is
only as strong as its weakest leg); `UNDEVELOPED` and `DEFEATED` share the bottom rank, with
ties broken toward `DEFEATED`, because a refuted leg is worse news than an unexamined one.

Missing evidence is never omitted: a claim with no supporting artefact is emitted as an
`UNDEVELOPED` node with `toBeSupported: true`. Silently dropping it would manufacture
confidence.

Every hole label becomes a named SACM `Assumption`. An untranslated construct is not an
absence — it is an assumption the argument rests on, and it must appear in the argument
structure.

A top claim coming out `UNDEVELOPED` on a real corpus is the correct answer, not a bug in
the tool.

## 5. What this system does NOT establish

* **Transpiler faithfulness is tested, never proved.** There is no theorem relating the
  Joern CPG, the exported JSON, the printed Lean term, and the source program's actual
  meaning. The evidence is differential testing on the corpus's own test suite plus the
  determinism of the printer. The ledger prints `NOT PROVED : transpiler faithfulness` for
  this reason, and G2 is `TEST` evidence, never `PROOF`.
* **Conformance is sampling, not quantification.** It covers the cases the repository's
  test suite exercises, on values the harness can faithfully encode. Functions the suite
  never reaches, arguments it cannot encode (floats, sets, locks, very wide containers),
  and receivers Core cannot represent as objects (`tuple`/`dict` subclasses) are refused
  and counted, not compared. These structural ceilings bound how much of a real codebase
  this oracle can reach regardless of translation coverage.
* **Hole-freedom does not imply the program runs.** It is an upper bound. Call-closure
  removes the invisible-callee failure mode; execution settles the rest.
* **A verified core is not a verified repository.** The whole codebase will never be
  formalized; that is a design decision. Everything outside the core is covered by declared
  assumptions and boundary contracts.
* **The axiom sweep has an explicit root module.** A root of `Autoform` supplies repository
  evidence; a generated proof root supplies its own theorem inventory and imported
  dependencies. Repository evidence alone cannot support a claim about a different
  proof module. Historical reports without current artifact bindings remain weaker.
* **The proof portfolio does not prove much yet.** Tiers 1–2 are real (including
  `bv_decide`, whose LRAT certificate is kernel-checked, so it adds no trusted code); the
  external SMT path produces an *opinion recorded on an open obligation* and cannot close a
  goal, because no Lean proof is reconstructed from a solver's answer; the neural tier is
  off by default and its output is untrusted text that must re-elaborate and pass screening
  like any other candidate.
* **Nothing here is a security claim.** Effect classification is a heuristic over pattern
  lists, not a soundness result.

### What the sandbox does and does not do

Every process that runs the code under test — the differential oracle (which traces the
corpus's own test suite in its own process, so it re-executes itself confined), its Node,
JVM and Go drivers, the native C worker, the harness native replay (`verifier.native_replay`), the nl tracer,
runtime runner, coverage fuzzer and emitted-test `pytest` — is launched through one layer, `scripts/sandbox.py`. The
subject gets no network and a filesystem it can read but write only inside its work
directory (plus, for the oracle, the report directory, `.lake` and the oracle cache); its
`TMPDIR` is moved inside the work directory so the shared temp directory is not a hole.
On macOS this is `sandbox-exec` with a generated seatbelt profile (`deny network*`,
`deny file-write*` with the work directory allowed); on Linux it is `bwrap` (host tree
read-only, work directory bound read-write, empty network namespace) or, failing that,
`unshare -rn`, which denies the network and binds the subject's tree read-only but does
**not** deny writes elsewhere — its record says so. The existing deadlines and
process-group kills are unchanged: every mechanism execs the subject in place or dies with
its parent.

What it does: stops the two things this document assumes the subject cannot do, reach the
network and write outside its scratch tree, and makes the confinement part of the evidence.
`conformance.json`, `native-build.json`, `emit.json`, `model.meta.json`, `fuzz.json`,
`run.json` and the harness replay record carry `sandbox: {mechanism, enforced, ...}`; a run entered without a mechanism
**refuses** and says what to install; `AUTOFORM_SANDBOX=off` is the only way to run
unconfined and it is written into every one of those artifacts as `enforced: false`.
`tests/test_sandbox.py` is the exit criterion: a subject that connects to a listening
port and writes beside its work directory fails at both, in Python and in C through the
native worker, and the same fixtures succeed unsandboxed in the control run.

What it does not do: it is not a container, not a syscall filter, not a limit on CPU,
memory or descriptors (the deadlines and the worker's core limit are), not a defence
against a kernel or `sandbox-exec` defect, and it does not hide the host from the subject
— everything readable stays readable, including this repository and the corpus. The
`unshare` fallback confines the network only. A subject that already runs inside the
sandbox launches its children unconfined-by-us but inside the same sandbox (recorded as
`inherited: true`). None of this changes what a conformance figure means; it changes what a
run can do to the machine that produced it.

## 6. How to check any of this yourself

Every figure in this repository is regenerable.

```sh
lake build && python3 scripts/audit_all.py --strict   # axioms, escapes, kernel replay
cat audit.json                                        # lean4checker key: which leanchecker mode ran
python3 scripts/differential.py ast-<M>.json <src> <M> 5 && cat conformance.json
python3 scripts/core_oracle.py ast-<M>.json <M> <src>  && cat core-oracle.json
python3 scripts/mutate.py <lean-file> <module>         && cat mutation.json
python3 scripts/sacm.py --module <M>                   && cat sacm-<M>.json
cat ledger-<M>.json
```

If a document and an artefact disagree, the artefact wins and the document is a bug.
