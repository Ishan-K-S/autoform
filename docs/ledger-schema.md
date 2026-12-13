# The trust ledger as a SACM assurance case

The ledger (STRATEGY.md §3) is a statement of *what is proved, about what model, under
what assumptions*. It was previously ad-hoc text. This document specifies it as a **SACM
profile**: the model, the evidence types, and the rules for combining them into a claim.
`scripts/sacm.py` emits it.

## Why SACM and not a bespoke format

STRATEGY.md §10: the "composition calculus for heterogeneous verification evidence" is
the assurance-case field, standardized for decades in safety-critical engineering. We
adopt rather than invent.

- **SACM** — OMG *Structured Assurance Case Metamodel* v2.1. Unifies and extends **GSN**
  (Goal Structuring Notation: goals, strategies, solutions, contexts, assumptions,
  undeveloped goals) and **CAE** (Claims–Arguments–Evidence). It models exactly our three
  concerns: *arguments* (claims + inferential links), *artifacts* (evidence with
  traceability), and *terminology*.
- **Isabelle/SACM** — arXiv:2009.12154. Integration of mechanized formal proof into SACM
  assurance cases. SACM claims admit **structured expressions**, so a formal statement
  (`∀ σ, evalStmt f σ ≈ spec_f σ`) embeds directly in the claim rather than being
  paraphrased in prose; proof results become first-class artifacts referenced by those
  claims. We port that pattern to Lean.
- **Envelope**: in-toto Statement v1 / SLSA style — `subject` (the evidence files, by
  sha256 digest) + `predicateType` + `predicate` (the SACM case). Provenance and
  transport are not our problem to solve.
- **Domain precedent** for arguing *from* formal evidence: DO-178C / DO-333 (formal
  methods supplement), ISO 26262. Tooling precedent: ACCESS (arXiv:2403.15236),
  Adelard/ASCE, AMASS/OpenCert.

Ours is the last mile only: the domain-specific evidence types below and their combination
rules.

## Node vocabulary (the profile)

| Emitted `sacmClass` | SACM / GSN counterpart | Use here |
|---|---|---|
| `Claim` | Claim / GSN Goal | Top claim `G1`, sub-claims `G2`–`G5` and their narrowed siblings `G2.1`, `G2.2`, `G3.1`, `G3.2`, `G3.3`, `G5.1`, `G.CONTRACT`, defeaters `D*` |
| `Claim` with `assumed: true` | Assumption (GSN oval) | One per hole label; plus context claims `C*` |
| `ArgumentReasoning` | ArgumentReasoning / GSN Strategy | `S1`: decomposition over failure modes |
| `ArtifactReference` | ArtifactReference / GSN Solution | `E1`–`E7`, each naming a file on disk, each tagged `evidenceKind` (`E7` only when `core-oracle.json` is tagged for the module) |
| `AssertedRelationship` | AssertedInference / AssertedEvidence / AssertedChallenge | typed `SUPPORTS` or `COUNTERS` |
| `TerminologyElement` | TerminologyPackage | *hole*, *verifiable core*, *conformance rate*, *axiom basis*, *tested, not proved*, *coverage of a claim* |

`toBeSupported: true` is GSN's undeveloped-goal diamond.

## Evidence types

| Id | Metric | Source artifact | Produced by |
|---|---|---|---|
| `E1` | conformance rate (`agree/total`, divergence count, runtime) | `conformance.json` | `scripts/differential.py` |
| `E2` | verifiable-core fraction, hole occurrences, distinct causes | `ast-<Module>.json` | `cartographer/export_ast.sc` |
| `E3` | mutation score (`killed/total`) | `mutation.json` | `scripts/mutate.py` (source-level mutation gate) |
| `E4` | axiom basis, theorem count | `axioms.json`, falling back to `audit.json`'s `axiom_sweep` | `#audit_axioms` (`Autoform/Harness/Audit.lean`) |
| `E5` | population context: function count, purity, effect histogram | `formalization-graph.json` | `cartographer/formalization_graph.sc` |
| `E6` | call-closed core (`verifiableCore` = `closedByTranslation`), `closedByContract` with `contractsUsed`, `dynamicHoleRisk` | `ledger-<Module>.json` | `Program.ledgerJson` (`Autoform/Ledger.lean`) |
| `E7` | execution over the claimed core: `claimed`, `survived`, `refuted`, `refutedOnRealInput`, `neverExercised`; `TEST`, `DEFEATED` if any function holed | `core-oracle.json` (only when tagged for this module) | `scripts/core_oracle.py` |

Besides the artifacts above, `sacm.py` also reads `contracts-<Module>.json` (contract-relative
theorems, see below) and `audit.json` (the repo-wide fallback for `E4`/`G5`).

`E5` is **context, not support**: the formalization graph is corpus-scoped, not
module-scoped, so it is attached to the strategy with an explicit context claim saying so.

## The argument structure

```
G1  module M behaves as specified
└── S1  argue over the four independent failure modes
    ├── G2  faithfulness   — over ALL translated functions   [coverage-capped, R8]  ← E1
    │   ├── G2.1  … over the functions the harness EXERCISED  [TEST, not PROOF]
    │   └── G2.2  … over the remainder, never reached         [UNDEVELOPED]
    ├── G3  coverage       — every function translated without holes            ← E2
    │   ├── G3.1  the hole-free AND call-closed core is statically clean [STATIC] ← E6
    │   └── G3.2  that core is hole-free at RUNTIME too       [needs execution]
    ├── G4  adequacy       — the specifications are non-vacuous                 ← E3
    └── G5  proof validity — kernel-checked, no unsound axiom                   ← E4
        └── G5.1  … over the repository the sweep actually covers  [PROOF]
    + one Assumption node per distinct hole label
    + one Assumption node `A.dialect:<language>` when conformance.json has `dialect_is_exact: false`
    + G3.3 / G.CONTRACT, D3.1, E7 when ledger / contracts / core-oracle artifacts are present
```

The four legs are chosen to be the four independent ways the pipeline can be wrong
(STRATEGY.md §5): the semantics may not match the runtime; the translation may be
incomplete; the specification may be vacuous; the proof may rest on an unsound basis.

## Status lattice

| Status | Meaning |
|---|---|
| `SUPPORTED` | threshold met, no unaddressed defeater |
| `WEAK` | threshold met, but a defeater or provenance gap is unaddressed |
| `UNSUPPORTED` | evidence exists but does not reach the threshold |
| `DEFEATED` | evidence exists and *contradicts* the claim |
| `UNDEVELOPED` | no evidence artifact at all — GSN undeveloped goal |
| `ASSUMED` | asserted without support, on purpose, and visibly |

Order: `UNDEVELOPED ≈ DEFEATED < UNSUPPORTED < WEAK < SUPPORTED`.

### Evidence kind — orthogonal to status

Status says how strong the result was; `evidenceKind` says what kind of thing was done.
They are independent axes; collapsing them makes a green tick read as a proof.

| `evidenceKind` | Means | Quantifies over |
|---|---|---|
| `PROOF` | kernel-checked in Lean | all inputs |
| `TEST` | sampled execution against an independent oracle | the sample |
| `STATIC` | computed from the artifact itself | the artifact, as an **upper bound** (§17) |

A claim with `evidenceKind: TEST` is not a proved claim regardless of status. `proved` is
emitted on every claim node, and `G1` carries an explicit blocker saying faithfulness is
tested rather than proved. This is the SACM-side statement of what `Autoform/Ledger.lean`
prints as `NOT PROVED : transpiler faithfulness — see conformance.json`. `G2.1` is
`SUPPORTED; TEST`, and neither `G2` nor `G1` asserts that faithfulness is proved.

### Coverage — stated on every quantified claim

Every claim quantified over a population carries a `scope` object naming that population,
how much of it the evidence touched, and the resulting fraction. A status with no stated
scope is not interpretable, so scope is emitted even when coverage is total.

## Combination rules — when does a claim count as supported?

**R0 (conjunction).** A parent claim is at most as strong as its weakest supporting leg.
There is no averaging. Ties at rank 0 resolve to `DEFEATED` over `UNDEVELOPED`: a refuted
leg is worse news than an unexamined one.

**R8 (coverage bound — applies to every rule below).** A claim quantified over a
population may not be `SUPPORTED` unless the evidence touched **all** of that population.
Coverage ≥ 80% caps at `WEAK`; below that, `UNSUPPORTED`. The fraction is recorded in the
claim's `scope`, and where coverage is partial an undefeated **coverage defeater** (`D2`)
is attached to the claim.

The rule follows from an over-claim: `G2` read `SUPPORTED` off 104 agreeing cases
covering **92 of 238 functions** (a snapshot; the population was 238 when that
conformance run was taken and is now 209 — the ratio, not the denominator, is the point), a claim quantified over "the translated functions"
resting on evidence touching 39% of them. `divergences == 0` says nothing about the 146
functions no case reached.

The cap is not the preferred remedy. Where the exercised subject can be named, narrow the
claim to it and add a sibling goal for the remainder. Narrowing keeps the claim true;
capping the status of an over-broad claim leaves a false claim on the page with a hedge
attached. The cap is the fallback for when the covered subset cannot be named.

**R9 (proved ≠ tested).** `evidenceKind` is recorded on every claim and every artifact
reference, and a `TEST`-discharged claim never counts as proved regardless of status. `G1`
asserts behaviour for all inputs, so a `TEST` faithfulness leg is an explicit blocker on
it. This keeps the assurance case in step with the trust ledger's `NOT PROVED` line
instead of contradicting it.

**R1 (faithfulness, `G2`).** Three separate questions, previously collapsed into one:

- *Did the compared cases agree?* `total == 0` → `UNSUPPORTED` (a vacuous oracle reports no
  evidence; this is `cachetools` before §19). `divergences > 0` → `DEFEATED`; a single
  divergence refutes the semantics on that corpus and nothing else in the case repairs it.
  `agree == total > 0` → threshold met; fewer agreeing than total cases without a
  divergence is `UNSUPPORTED`.
- *How much of the subject was compared?* R8. `G2.1` is narrowed to the
  `functions_covered` the harness actually exercised and may be `SUPPORTED` there; `G2.2`
  covers the remainder (emitted only when some functions were not exercised) and is
  `UNDEVELOPED` because there is no evidence about it at all;
  `G2` is their conjunction, additionally coverage-capped.
- *What kind of evidence is it?* `TEST` (R9). It is how floored modulo, short-circuit
  evaluation, `-INT_MIN` and private name mangling were caught, but it is not a theorem.

Provenance is unchanged: an untagged `conformance.json` caps any positive result at
`WEAK`; one tagged for another module makes the leg `UNDEVELOPED` and **no** `G2.1`/`G2.2`
are synthesised from it.

**R2 (coverage, `G3`).** `SUPPORTED` iff the exported AST has at least one function and
zero holes; any hole (or no functions) makes it `UNSUPPORTED`; no `ast-<Module>.json` is
`UNDEVELOPED`. The restricted claims are where the earned status lives, and §17 forces
them apart:

- `G3.1` — the **hole-free *and* call-closed** core (`verifiableCore` from
  `ledger-<Module>.json`, E6) is *statically* free of untranslated constructs. `SUPPORTED`
  when the core is non-empty (`UNSUPPORTED` when it is empty), `evidenceKind: STATIC`, with the core's size in `scope`. Static hole-freedom alone is
  **not** enough: a call to an untranslated function is indistinguishable in the AST from a
  call to a translated one, so without the ledger's call-closure figure the claim is capped
  at `WEAK` and says so.
- `G3.2` — that core is hole-free *at runtime*. This is what a reader hears `G3.1` say, and
  static analysis cannot discharge it: `dynamic-hole risk` counts the constructs that may
  hole on some input. `SUPPORTED` only when that risk is 0; otherwise it starts at `WEAK`
  and is coverage-capped by how many functions execution has actually reached (R8) — 92/238 as measured at the time
  on `cachetools`, hence `UNSUPPORTED`.
- Defeater `D3` records the reason: `Func.total` is computed from the same AST it
  describes, so it cannot see what the interpreter does with that AST.

**R3 (adequacy, `G4`).** `SUPPORTED` iff every mutant is killed, `evidenceKind: TEST`,
and the run is complete: any `UNTESTED` specification, any inconclusive or coarsely
attributed result, or a `mutation.json` whose `status` is not `OK` (or whose
`restored_build.exit_code` is not 0) caps it at `WEAK`; survivors make it `UNSUPPORTED`.
Absent `mutation.json`, `UNDEVELOPED`. Mutation evidence scoped to a different subject is
`UNDEVELOPED`, not borrowed: the gate runs over the Imp reference semantics, not over
translated modules, so its score is real but off-subject.

**R4 (proof validity, `G5`).** `DEFEATED` if an axiom whose name contains `sorry`, or any
leak, appears in the basis, or if the audit / independent kernel replay did not pass
(`verdict.pass`, sweep `CLEAN`, and the `lean4checker` key of `audit.json`, which records the
`leanchecker` replay, `VERIFIED` with return code 0). Otherwise `SUPPORTED` requires
at least one recorded declaration **and** module scope; an audit not bound to the current
proof source and compiled imports (`artifact_current` false, i.e. a legacy `axioms.json` or
a replay whose recorded `lean4checker.mode` is not `fresh`) caps it at `WEAK`. The fallback source
`audit.json:axiom_sweep` is **repo-wide**, so by the same provenance standard applied to
`conformance.json` and `mutation.json` it caps `G5` at `WEAK` — it is not off-subject (the
module is interpreted by the very environment that was swept), but it is not evidence about
theorems specific to this module, of which there are none. What the sweep *does* earn is
asserted as the narrowed sibling `G5.1`, `SUPPORTED; PROOF`, over the repository, with the
replay result (`audit.json`'s `lean4checker` key) attached and a context claim `C2` saying so. When `audit.json`'s
`root_module` is `Autoform.SpecsGen.<Module>` the sweep is treated as module-scoped (using
`root_theorems`/`root_axioms`) and no repo-wide cap applies. Zero declarations is
`UNSUPPORTED`.

**R-contract (contract-relative theorems).** If `contracts-<Module>.json` is tagged for the
module, claim `G.CONTRACT` (`PROOF`) is linked to the top claim with one
`G.CONTRACT.<theorem>` child per entry; each `relativeTo` item becomes an Assumption
`A.<theorem>.<label>` attached to that theorem only, never to `G1`. A theorem with
`satisfiable: false` is `DEFEATED` (an unsatisfiable environment proves every spec,
`refinesUnder_of_unsatisfiable`), and `G.CONTRACT` takes the weakest child. No theorems means
`UNDEVELOPED`.

**R-oracle (execution over the core).** If `core-oracle.json` is tagged for the module, `G3.2`
is settled by it rather than estimated from conformance coverage: `DEFEATED` if any claimed-core
function holed, `SUPPORTED` if all survived, else `WEAK`; `E7` records the counts. When
any function holed, defeater `D3.1` (`DEFEATED`) counters `G3.1`. `D3` is attached only while
`G3.2` is not `SUPPORTED`.

**R5 (holes become assumptions).** Every distinct hole label becomes a named `Assumption`
node carrying its occurrence count and example sites, linked to both `G3` and `G1`. An
untranslated construct is a premise the argument rests on, not an absence from it.

**R6 (top claim, `G1`).** Assertable only if the conjunction of `G2`–`G5` (R0) gives
`SUPPORTED` after two further caps in `sacm.py`: any hole occurrence (the hole assumptions of
R5) forces at most `UNSUPPORTED`, and a `G2` discharged by `TEST` (R9) forces at most `WEAK`.
Only these two are checked; other assumption nodes (dialect, contract) and other `TEST`
legs such as `G4` do not by themselves block `G1`. The blockers are listed on the node.

**R7 (nothing vanishes).** A claim with no evidence is emitted as `UNDEVELOPED`, never
omitted; absence of a node must not be readable as absence of a problem. Conversely, R8/R9
must not be used to reduce every claim to `UNDEVELOPED`. Each restriction above comes with a
narrowed sibling stating what is earned — `G2.1`, `G3.1`, `G5.1` — so the case reports a
trust boundary.

## Usage

```sh
scripts/sacm.py --module Cachetools [--out sacm-Cachetools.json] \
                [--markdown sacm-Cachetools.md] [--root .] [--quiet]
```

Reads whichever artifacts exist and marks the rest `UNDEVELOPED`. Writes an in-toto
Statement whose predicate is the SACM case, and prints the argument tree. Exit status is 0
only if the top claim is assertable, so it can be used as a CI gate.

## The `ledger-<Module>.json` record (`E6`)

Emitted by `Program.ledgerJson` (`Autoform/Ledger.lean`), rendered by `scripts/ledger.py`
through `scripts/ledger.lean.tmpl`, which fails loudly if `callClosureAgrees` is false.
Fields: `module`, `dialect`, `functions`, `nodes`, `holes`, `holeFree`, `verifiableCore`,
`closedByTranslation` (always equal to `verifiableCore`), `closedByContract`,
`contractsUsed` (`[{callee, sites}]`), `dynamicHoleRisk`, `holesByLabel`
(`[{label, count}]`). `sacm.py` accepts it only when `module` matches the case's module.

## Closure by contract in `E6`

`closedByContract` counts hole-free functions that are **not** in `verifiableCore` but
whose every open callee is in the dialect's `contractedCallees` list (`Autoform/Ledger.lean`);
`contractsUsed` names those callees with their call-site counts. The two closure numbers
are reported side by side and never summed: `closedByTranslation` supports `G3.1`
unconditionally, while a function closed by contract supports a claim only together with
an `Assumption` node per contracted callee (docs/contracts.md, "The API for assumption
extraction"). `scripts/sacm.py` consumes both fields. When `closedByContract` is non-zero it
emits a narrowed claim `G3.3` ("a further N hole-free functions are call-closed once the
contracted callees are assumed to behave as their contracts state"), `STATIC` evidence,
supported by the ledger reference `E6` and linked under `G3` beside `G3.1`; and one
`Assumption` node `A.contract:<callee>` per `contractsUsed` entry, with `occurrences` set to
its `sites`, linked to `G3.3` only. Nothing is linked to `G3.1`, whose count stays
`verifiableCore`, or to the top claim, so no status elsewhere in the case moves; `E6.value`
carries both fields verbatim and the summary reports them as `counts.closedByContract` and
`counts.contractAssumptions`. A ledger that reports closure by contract but names no callee
leaves `G3.3` `UNSUPPORTED`: the premise cannot be stated, so the closure is not earned.
