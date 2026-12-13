# The trust ledger as a SACM assurance case

The ledger (STRATEGY.md §3) states *what is proved, about what model, under what assumptions*. This document specifies it as a **SACM profile** (nodes, evidence types, combination rules), replacing the earlier ad-hoc text. `scripts/sacm.py` emits it.

```mermaid
flowchart LR
  A["Evidence artifacts<br/>E1-E7"] --> B["scripts/sacm.py"]
  B --> C["SACM case<br/>claims, evidence, assumptions"]
  C --> D["in-toto Statement v1<br/>subject = sha256 of files"]
  C --> E["Exit 0 only if G1<br/>is assertable (CI gate)"]
```

## Why SACM and not a bespoke format

STRATEGY.md §10: the "composition calculus for heterogeneous verification evidence" is the assurance-case field, standardized for decades. We adopt it; ours is the last mile (the evidence types and combination rules below).

| Source | What we take |
|---|---|
| **SACM**, OMG *Structured Assurance Case Metamodel* v2.1 | Unifies **GSN** (goals, strategies, solutions, contexts, assumptions, undeveloped goals) and **CAE** (Claims–Arguments–Evidence): *arguments*, *artifacts*, *terminology* |
| **Isabelle/SACM**, arXiv:2009.12154 | Formal proof inside SACM; **structured expressions** embed `∀ σ, evalStmt f σ ≈ spec_f σ` directly; proof results are first-class artifacts. Ported to Lean |
| **Envelope**: in-toto Statement v1 / SLSA style | `subject` (evidence files, sha256) + `predicateType` + `predicate` (the SACM case) |
| **Precedent** | DO-178C / DO-333, ISO 26262. Tooling: ACCESS (arXiv:2403.15236), Adelard/ASCE, AMASS/OpenCert |

## Node vocabulary (the profile)

| Emitted `sacmClass` | SACM / GSN counterpart | Use here |
|---|---|---|
| `Claim` | Claim / GSN Goal | Top claim `G1`, sub-claims `G2`–`G5` and narrowed siblings `G2.1`, `G2.2`, `G3.1`, `G3.2`, `G3.3`, `G5.1`, `G.CONTRACT`, defeaters `D*` |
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

`sacm.py` also reads `contracts-<Module>.json` (contract-relative theorems) and `audit.json` (repo-wide fallback for `E4`/`G5`). `E5` is **context, not support**: the graph is corpus-scoped, so it hangs off the strategy with an explicit context claim.

## The argument structure

```mermaid
flowchart TD
  G1["G1 module M behaves as specified"] --> S1["S1 argue over four<br/>independent failure modes"]
  S1 --> G2["G2 faithfulness (R8-capped)<br/>E1"]
  S1 --> G3["G3 coverage<br/>E2"]
  S1 --> G4["G4 adequacy<br/>E3"]
  S1 --> G5["G5 proof validity<br/>E4"]
  G2 --> G21["G2.1 exercised functions<br/>TEST, not PROOF"]
  G2 --> G22["G2.2 remainder<br/>UNDEVELOPED"]
  G3 --> G31["G3.1 hole-free AND call-closed core<br/>STATIC, E6"]
  G3 --> G32["G3.2 core hole-free at runtime<br/>needs execution"]
  G5 --> G51["G5.1 repo the sweep covers<br/>PROOF"]
```

Plus: one Assumption node per distinct hole label; one Assumption node `A.dialect:<language>` when `conformance.json` has `dialect_is_exact: false`; `G3.3` / `G.CONTRACT`, `D3.1`, `E7` when ledger / contracts / core-oracle artifacts are present.

The four legs are the independent ways the pipeline can be wrong (STRATEGY.md §5): semantics differ from the runtime (`G2`); translation incomplete (`G3`); specification vacuous (`G4`); proof on an unsound basis (`G5`).

## Status lattice

```mermaid
flowchart LR
  U["UNDEVELOPED<br/>= DEFEATED (rank 0)"] --> N["UNSUPPORTED"] --> W["WEAK"] --> S["SUPPORTED"]
```

Order: `UNDEVELOPED ≈ DEFEATED < UNSUPPORTED < WEAK < SUPPORTED`.

| Status | Meaning |
|---|---|
| `SUPPORTED` | threshold met, no unaddressed defeater |
| `WEAK` | threshold met, but a defeater or provenance gap is unaddressed |
| `UNSUPPORTED` | evidence exists but does not reach the threshold |
| `DEFEATED` | evidence exists and *contradicts* the claim |
| `UNDEVELOPED` | no evidence artifact at all (GSN undeveloped goal) |
| `ASSUMED` | asserted without support, on purpose, and visibly |

### Evidence kind — orthogonal to status

Status = how strong; `evidenceKind` = what kind of thing was done. Collapsing them makes a green tick read as a proof.

| `evidenceKind` | Means | Quantifies over |
|---|---|---|
| `PROOF` | kernel-checked in Lean | all inputs |
| `TEST` | sampled execution against an independent oracle | the sample |
| `STATIC` | computed from the artifact itself | the artifact, as an **upper bound** (§17) |

`TEST` is never proved, whatever the status. `proved` is emitted on every claim node; `G1` carries a blocker that faithfulness is tested, the SACM form of `Autoform/Ledger.lean`'s `NOT PROVED : transpiler faithfulness — see conformance.json`. `G2.1` is `SUPPORTED; TEST`; neither `G2` nor `G1` asserts faithfulness is proved.

### Coverage — stated on every quantified claim

Every claim over a population carries a `scope` object (population, how much evidence touched, fraction), emitted even when coverage is total.

## Combination rules — when does a claim count as supported?

```mermaid
flowchart TD
  E["Evidence per leg"] --> L["Leg rules R1-R4<br/>(+ R-contract, R-oracle)"]
  L --> C["R8 coverage cap<br/>R9 TEST is not proved"]
  C --> J["R0 conjunction<br/>weakest leg wins"]
  H["R5 holes = assumptions"] --> T
  J --> T["R6 top claim G1<br/>caps: any hole -> UNSUPPORTED<br/>TEST in G2 -> WEAK"]
```

| Rule | Statement |
|---|---|
| **R0** conjunction | A parent is at most its weakest leg; no averaging. Rank-0 ties resolve to `DEFEATED` over `UNDEVELOPED` (refuted is worse than unexamined). |
| **R8** coverage bound (applies to every rule below) | A population claim is `SUPPORTED` only if evidence touched **all** of it. Coverage ≥ 80% caps at `WEAK`; below, `UNSUPPORTED`. Fraction in `scope`; partial coverage attaches an undefeated **coverage defeater** (`D2`). |
| **R9** proved ≠ tested | `evidenceKind` is on every claim and artifact reference; `TEST` never counts as proved. `G1` is about all inputs, so a `TEST` faithfulness leg blocks it, matching the ledger's `NOT PROVED` line. |
| **R5** holes become assumptions | Each distinct hole label becomes a named `Assumption` node (occurrence count, example sites) linked to `G3` and `G1`: an untranslated construct is a premise, not an absence. |
| **R6** top claim `G1` | Assertable only if the conjunction of `G2`–`G5` (R0) is `SUPPORTED` after two more caps in `sacm.py`: any hole occurrence (R5) → at most `UNSUPPORTED`; `G2` discharged by `TEST` (R9) → at most `WEAK`. Only these two are checked; other assumptions (dialect, contract) and other `TEST` legs such as `G4` do not by themselves block `G1`. Blockers are listed on the node. |
| **R7** nothing vanishes | No evidence → `UNDEVELOPED`, never omitted. R8/R9 must not reduce every claim to `UNDEVELOPED`: each restriction has a narrowed sibling stating what is earned (`G2.1`, `G3.1`, `G5.1`), so the case reports a trust boundary. |

**Why R8.** `G2` once read `SUPPORTED` off 104 agreeing cases covering **92 of 238 functions** (a snapshot; the population was 238 at that run and is now 209; the ratio is the point), i.e. evidence touching 39%. `divergences == 0` says nothing about the 146 functions no case reached.

**Narrow before capping.** Where the exercised subject can be named, narrow the claim and add a sibling for the remainder: narrowing keeps the claim true; capping leaves a false claim with a hedge. The cap is the fallback when the subset cannot be named.

### R1 — faithfulness (`G2`)

Three separate questions, previously collapsed into one:

| Question | Rule |
|---|---|
| Did compared cases agree? | `total == 0` → `UNSUPPORTED` (vacuous oracle; `cachetools` before §19). `divergences > 0` → `DEFEATED` (one divergence refutes the semantics on that corpus). `agree == total > 0` → threshold met; fewer agreeing than total, no divergence → `UNSUPPORTED`. |
| How much was compared? | R8. `G2.1` is narrowed to the `functions_covered` the harness exercised and may be `SUPPORTED`; `G2.2` is the remainder (emitted only if some functions were not exercised), `UNDEVELOPED`; `G2` is their conjunction, coverage-capped. |
| What kind of evidence? | `TEST` (R9): caught floored modulo, short-circuit evaluation, `-INT_MIN` and private name mangling; not a theorem. |

Provenance: an untagged `conformance.json` caps any positive result at `WEAK`; one tagged for another module makes the leg `UNDEVELOPED` and **no** `G2.1`/`G2.2` are synthesised.

### R2 — coverage (`G3`)

`SUPPORTED` iff the exported AST has at least one function and zero holes; any hole (or no functions) → `UNSUPPORTED`; no `ast-<Module>.json` → `UNDEVELOPED`. The earned status lives in the restricted claims, which §17 forces apart:

| Claim | Statement and status |
|---|---|
| `G3.1` | The **hole-free *and* call-closed** core (`verifiableCore` from `ledger-<Module>.json`, E6) is *statically* free of untranslated constructs. `SUPPORTED` if the core is non-empty (else `UNSUPPORTED`), `evidenceKind: STATIC`, size in `scope`. Static hole-freedom alone is **not** enough (a call to an untranslated function looks like any other call in the AST), so without the ledger's call-closure figure it is capped at `WEAK` and says so. |
| `G3.2` | That core is hole-free *at runtime*; static analysis cannot discharge it (`dynamic-hole risk` counts constructs that may hole on some input). `SUPPORTED` only when that risk is 0; else starts at `WEAK`, coverage-capped by functions execution reached (R8): 92/238 as measured at the time on `cachetools`, hence `UNSUPPORTED`. |
| `D3` | Defeater: `Func.total` is computed from the same AST it describes, so it cannot see what the interpreter does with it. |

### R3 — adequacy (`G4`)

- `SUPPORTED` iff every mutant is killed, `evidenceKind: TEST`, and the run is complete.
- Capped at `WEAK` by: any `UNTESTED` specification; any inconclusive or coarsely attributed result; a `mutation.json` whose `status` is not `OK` (or whose `restored_build.exit_code` is not 0).
- Survivors → `UNSUPPORTED`. Absent `mutation.json` → `UNDEVELOPED`.
- Mutation evidence for a different subject is `UNDEVELOPED`, not borrowed: the gate runs over the Imp reference semantics, so its score is real but off-subject.

### R4 — proof validity (`G5`)

```mermaid
flowchart TD
  A["audit / axioms input"] --> D{"sorry axiom, any leak,<br/>or audit / replay not passed?"}
  D -- yes --> X["DEFEATED"]
  D -- no --> Z{"zero declarations?"}
  Z -- yes --> U["UNSUPPORTED"]
  Z -- no --> F{"artifact_current false, or<br/>repo-wide fallback?"}
  F -- yes --> W["WEAK + sibling G5.1"]
  F -- no --> S["SUPPORTED<br/>needs module scope"]
```

- `DEFEATED` if an axiom whose name contains `sorry`, or any leak, appears in the basis, or if the audit / independent kernel replay did not pass (`verdict.pass`, sweep `CLEAN`, and the `lean4checker` key of `audit.json`, which records the `leanchecker` replay, `VERIFIED` with return code 0).
- Otherwise `SUPPORTED` requires at least one recorded declaration **and** module scope. Zero declarations is `UNSUPPORTED`.
- An audit not bound to the current proof source and compiled imports (`artifact_current` false, i.e. a legacy `axioms.json` or a replay whose recorded `lean4checker.mode` is not `fresh`) caps it at `WEAK`.
- The fallback `audit.json:axiom_sweep` is **repo-wide**, so it caps `G5` at `WEAK`: not off-subject (the module is interpreted by the swept environment) but not about module-specific theorems, of which there are none.
- What the sweep earns is the narrowed sibling `G5.1`, `SUPPORTED; PROOF`, over the repository, with the replay result (`audit.json`'s `lean4checker` key) attached and context claim `C2`.
- When `audit.json`'s `root_module` is `Autoform.SpecsGen.<Module>` the sweep is module-scoped (using `root_theorems`/`root_axioms`) and no repo-wide cap applies.

### R-contract and R-oracle

| Rule | Behaviour |
|---|---|
| **R-contract** (contract-relative theorems) | If `contracts-<Module>.json` is tagged for the module, claim `G.CONTRACT` (`PROOF`) is linked to the top claim with one `G.CONTRACT.<theorem>` child per entry. Each `relativeTo` item becomes an Assumption `A.<theorem>.<label>` attached to that theorem only, never to `G1`. `satisfiable: false` → `DEFEATED` (an unsatisfiable environment proves every spec, `refinesUnder_of_unsatisfiable`). `G.CONTRACT` takes the weakest child; no theorems → `UNDEVELOPED`. |
| **R-oracle** (execution over the core) | If `core-oracle.json` is tagged for the module, `G3.2` is settled by it rather than estimated from conformance coverage: `DEFEATED` if any claimed-core function holed, `SUPPORTED` if all survived, else `WEAK`; `E7` records the counts. When any function holed, defeater `D3.1` (`DEFEATED`) counters `G3.1`. `D3` is attached only while `G3.2` is not `SUPPORTED`. |

## Usage

```sh
scripts/sacm.py --module Cachetools [--out sacm-Cachetools.json] \
                [--markdown sacm-Cachetools.md] [--root .] [--quiet]
```

Reads whichever artifacts exist, marks the rest `UNDEVELOPED`, writes an in-toto Statement (predicate = SACM case) and prints the argument tree. Exit 0 only if the top claim is assertable (usable as a CI gate).

## The `ledger-<Module>.json` record (`E6`)

Emitted by `Program.ledgerJson` (`Autoform/Ledger.lean`), rendered by `scripts/ledger.py` through `scripts/ledger.lean.tmpl`, which fails loudly if `callClosureAgrees` is false. Fields: `module`, `dialect`, `functions`, `nodes`, `holes`, `holeFree`, `verifiableCore`, `closedByTranslation` (always equal to `verifiableCore`), `closedByContract`, `contractsUsed` (`[{callee, sites}]`), `dynamicHoleRisk`, `holesByLabel` (`[{label, count}]`). `sacm.py` accepts it only when `module` matches the case's module.

## Closure by contract in `E6`

`closedByContract` counts hole-free functions **not** in `verifiableCore` whose every open callee is in the dialect's `contractedCallees` list (`Autoform/Ledger.lean`); `contractsUsed` names those callees with call-site counts.

```mermaid
flowchart LR
  L["ledger E6"] --> T["closedByTranslation<br/>= verifiableCore"] --> G31["G3.1<br/>unconditional"]
  L --> K["closedByContract"] --> G33["G3.3 STATIC<br/>(N further functions)"]
  L --> U["contractsUsed"] --> A["A.contract:callee<br/>occurrences = sites"] --> G33
```

- The two numbers are never summed: `closedByTranslation` supports `G3.1` unconditionally; closure by contract supports a claim only with an `Assumption` node per contracted callee (docs/contracts.md, "The API for assumption extraction").
- When `closedByContract` is non-zero, `scripts/sacm.py` emits narrowed claim `G3.3` ("a further N hole-free functions are call-closed once the contracted callees are assumed to behave as their contracts state"), `STATIC`, supported by `E6`, linked under `G3` beside `G3.1`; plus one `Assumption` `A.contract:<callee>` per `contractsUsed` entry (`occurrences` = its `sites`), linked to `G3.3` only.
- Nothing links to `G3.1` (count stays `verifiableCore`) or the top claim, so no other status moves. `E6.value` carries both fields verbatim; the summary reports `counts.closedByContract` and `counts.contractAssumptions`.
- Closure by contract with no named callee leaves `G3.3` `UNSUPPORTED`: the premise cannot be stated.
