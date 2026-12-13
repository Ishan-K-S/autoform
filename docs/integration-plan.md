# Plan: recording formalize, autoformalize, regress --machine and the Rust path as supporting evidence in `assure`

Status: design only. No code is changed by this document. Every claim cites `file:line` at the commit this branch was cut from. Anything not verifiable on this machine (Lean, Joern and lake are not installed) is marked UNVERIFIED.

**Summary.** Four producers (`formalize`, `autoformalize`, `regress --machine`, Rust regress) write reports outside `artifacts/pipeline/<Module>`. A new read-only reader would copy a digest and headline of each into a separate `supporting_evidence` key of `run.json`, behind a repeatable `--supporting KIND=PATH` option. It never enters `stages`, `guarantee.json` or the exit code. Rust assure is a separate writer and is not recorded into `assure.py`.

```mermaid
flowchart LR
  F["formalize<br/>artifacts/harness/Module"] --> R
  A["autoformalize<br/>artifacts/nl/Module"] --> R
  M["regress --machine<br/>artifacts/regression/Module/machine"] --> R
  X["Rust regress<br/>artifacts/regression/Module/rust"] --> R
  R["scripts/supporting_evidence.py<br/>summarize(kind, path)<br/>read-only, never raises"] --> S["run.json<br/>supporting_evidence[]"]
  R --> T["summary.md section<br/>only when non-empty"]
  G["guarantee.json, stages, exit code"] -. "untouched (R1-R5)" .- S
```

## 0. Ground rules this plan must not break

| # | Rule | Why (citations) |
|---|---|---|
| R1 | **Guarantee semantics untouched** | `scripts/guarantee.py:emit` decides `status` from a fixed list of required stages (`guarantee.py:54`), the audit, the mutation report and artifact digests (`guarantee.py:82-130`). `assure.py:369-372` turns any status other than `verified_scoped` into an issue. Supporting evidence must appear in neither. |
| R2 | **Never enters `self.stages`** | `finish()` computes `issues` from every `self.stages` entry whose status is not `completed` (`assure.py:334-335`); `issues` decides the exit code (`assure.py:411`), `execution_status` and `verification_complete` (`assure.py:338-339`). A supporting stage could turn a green run red or be mistaken for a required check. It gets its own key. |
| R3 | **`guarantee.json` byte-identical** | `evidence_sha256` is built from a fixed file list (`guarantee.py:156-163`) plus security/scope additions (`guarantee.py:184-196`). Supporting digests go into `run.json` only. |
| R4 | **No new keyword on `guarantee.emit`** | Tests replace it with `lambda *args: ...` (`tests/test_assurance.py:409`, `tests/test_assurance.py:425`); the call at `assure.py:366-368` passes keywords only when scope exists. |
| R5 | **Absent unless requested** | With no new option, `run.json` has no new key and `summary.md` no new line, so existing consumers and tests see identical bytes (modulo `updated_at`, `assure.py:133`). |

## 1. Common mechanism (shared by all four sources)

Smallest backward-compatible change, to be implemented later (not here):

```mermaid
flowchart TD
  P["main(): --supporting KIND=PATH<br/>(assure.py:415-421; assure.sh:30 forwards)"] --> I["Assurance.__init__(supporting=())<br/>(assure.py:63-65)"]
  I --> FN["finish(): after guarantee.emit,<br/>before write(run.json)<br/>(assure.py:366-375)"]
  FN --> D["data['supporting_evidence'] = [...]<br/>only if non-empty"]
  FN --> SM["summary.md builder (assure.py:380-409)<br/>section after stage table, before<br/>'A completed workflow is not a proof...'<br/>(assure.py:397-404)"]
```

1. New pure reader `scripts/supporting_evidence.py` with `summarize(kind, path) -> dict`. It only reads an already-written artifact; never runs the producer, takes no lock, never raises (unreadable or absent input yields `status: "unavailable"` with a reason; `assure.read` has this tolerant-reader shape, `assure.py:47-52`).
2. `Assurance.__init__` gets `supporting=()` (signature `assure.py:63-65`). `main()` gets a repeatable `--supporting KIND=PATH` (parser `assure.py:415-421`; `assure.sh` forwards `"$@"` unchanged, `assure.sh:30`).
3. In `finish()`, after `guarantee.emit` and before `write(run.json)` (`assure.py:366-375`), if `self.supporting` is non-empty set `data['supporting_evidence'] = [ {kind, path, sha256, status, exit_code?, headline, raises_guarantee: false} ... ]`. No other `data` key is touched; `execution_status`, `verification_complete`, `issues`, `guarantee_status` keep their meaning.
4. In the `summary.md` builder (`assure.py:380-409`), only when non-empty, insert after the stage table and before the "A completed workflow is not a proof..." sentence (`assure.py:397-404`): heading "Supporting evidence (not part of the guarantee)", one row per item, and the fixed sentence "These results do not change the guarantee status above."
5. Add the new filenames nowhere in `clear_outputs` (`assure.py:197-208`): the artifacts live outside `artifacts/pipeline/<Module>`, so assure neither produces nor deletes them; the `run.json` entry is regenerated on every `finish()`.
6. `autoform assure` (CLI) builds its command at `cli.py:1352-1355` and would need to forward the option: a second, separate change (Q1).

Item status vocabulary (descriptive only; nothing maps it to a guarantee level):

| status | meaning |
|---|---|
| `ok` | artifact read, producer reported nothing adverse |
| `findings` | producer reported findings or a divergence |
| `incomplete` | producer says so |
| `failed` | producer error record |
| `unavailable` | missing or malformed |

Known inconsistency: the Rust assure path emits `guarantee.status` of `"verified-cases"` / `"unverified"` (`scripts/rust_aeneas.py:1839-1870`, the status line in `write_assure`); the Python path uses `verified_scoped` / `unverified` (`guarantee.py:170`). The reader must copy, not translate.

## 2. `autoform formalize` (claim/judge/verify harness)

| | |
|---|---|
| **Writes today** | Dispatch `cli.py:1201-1205` to `autoform/harness/cli.py:main`. Default dir `<root>/artifacts/harness/<Module>` (`harness/pipeline.py:156`, `harness/cli.py:101`), distinct from assure's `artifacts/pipeline/<Module>` (`assure.py:74`). Files: `report.json`, `report.md`, `cpir.json`, `entities.json`, `ledger.json`, `certificates.json`, `jevbench.jsonl` (`harness/report.py:164-174`); decision log `decisions.jsonl` (`harness/pipeline.py:158`); optional `formalization-diff.md` with `--baseline` (`harness/cli.py:139-142`). `report.json` carries `schema_version=1`, `findings`, `suspected_bugs`, `model_defects`, `proof_values` (`harness/report.py:35-59`). Claim statuses come only from the verifier (`harness/pipeline.py:10-11`); "held" statuses: `PROVED`, `BOUNDED_PROVED`, `ASSUMPTION_DEPENDENT` (`harness/pipeline.py:25`). |
| **Input coupling** | Reads `ast-<Module>.json` from `artifacts/pipeline/<Module>/` (`harness/pipeline.py:66-71`); refuses to run unless the generated Lean module is built and current (`harness/pipeline.py:181-184`). So it runs after a successful `source`/`assure` and consumes its output; assure must not wait on it. |
| **Recording** | `--supporting formalize=artifacts/harness/<Module>`. Reader loads `<dir>/report.json`; records its `sha256`, `schema_version`, claim counts by status (from `claims`, whose `status` is set at `harness/pipeline.py:568`; see UNVERIFIED), `len(findings)`, `len(model_defects)`; `raises_guarantee: false`. A harness `PROVED` is a kernel result about a claim the harness chose (`harness/pipeline.py:10-11`), not about the conformance theorems in `guarantee.json`: shown beside, never merged into, `proofs`/`open_obligations` (`assure.py:353-356`). |
| **UNVERIFIED** | Exact `report.json` field names for per-status counts beyond those cited at `report.py:35-59`; write the reader against a fixture from the existing `tests/test_harness.py` helpers, not from this reading. |
| **Exit codes** | Unchanged: 0 ok, 1 findings (a refuted claim or, with `--baseline`, a lost claim), 2 error (`harness/cli.py:18,135,143-144`). For assure **no effect**: exit 1 recorded as `status: findings`, assure stays `1 if issues else 0` (`assure.py:411`); exit 2 yields `unavailable`/`failed` in the item only. An opt-in `--fail-on-supporting` is deliberately not proposed (Q2). |
| **Open** | Q-F1: tie results to the assure run (same module and `model_sha256`, `harness/pipeline.py:186`) and flag `stale` on mismatch? Proposed yes; owner confirms the field. Q-F2: surface a refuted harness claim prominently in `summary.md` though it does not affect status? |

### Tests proving no regression (reused by sections 3 to 5)

1. `test_assurance.py`, `test_cli.py`, `test_harness.py` unchanged and green (measured on this HEAD: test_assurance.py + test_harness.py together 102 passed, 2 skipped; test_cli.py 14 passed).
2. New: run `Assurance.finish()` twice on the same fixture tree (pattern of `tests/test_assurance.py:404-415`), with and without `supporting=[('formalize', dir)]`; assert `guarantee.json` bytes equal, `run.json` equal after dropping `updated_at` and `supporting_evidence`, `finish()` return value equal, `issues` equal.
3. New: fixture `report.json` with `findings` non-empty must not change the return value (still 0 when no issues) nor add `'supporting'` to `issues`.
4. New: missing/malformed/oversized/deeply nested `report.json` gives `unavailable`, no exception (use `deep_json.load` as `assure.read` does, `assure.py:49`).
5. New: `summary.md` bytes identical when `supporting` is empty.
6. New: `supporting_evidence` never appears in `self.stages` nor in `guarantee.json['evidence_sha256']`.

## 3. `autoform autoformalize` (natural-language autoformalizer)

| | |
|---|---|
| **Writes today** | Dispatch `cli.py:1206-1210` to `autoform/nl/pipeline.py:main`. Default dir `./artifacts/nl/<Module>` (`nl/pipeline.py:216`), distinct from assure's. Per-stage JSON from `schema.FILES`: `translation.json`, `english.json`, `statements.json`, `checks.json`, `proofs.json`, `emit.json`, `report.json`, `models.json`, `refine.json`, and with the judge `selection.json`, `adjudication.json`, `budget.json`, `decisions.jsonl`, `jevbench.jsonl` (`nl/schema.py:26-43`). `report.json` has `totals` and `findings.potential_bugs` (`nl/report.py:276-316`); `run()` returns `potential_bugs` (`nl/pipeline.py:423`); trust labelling in `TRUST` (`nl/report.py:315`). Writes pytest files into the target's `tests/autoform_generated/` unless `--no-emit` (`nl/pipeline.py:27-29` docstring and `nl/pipeline.py:205`). Spends model money (`budget_usd`, `cost_usd`, `nl/pipeline.py:236-238`). Statuses such as "bounded holds" come from checks; the judge never sets a status (docstring `nl/pipeline.py:25-26`). |
| **Name collision** | It writes its own `run.json` (stage hashes, status, wall time, `cost_usd`) into that dir (`nl/pipeline.py:236-238`) with a different schema from assure's (`assure.py:129-134`). Fine while the dirs differ; the reader must never be pointed at `artifacts/pipeline/<Module>`. |
| **Recording** | `--supporting autoformalize=artifacts/nl/<Module>`. Loads `<dir>/report.json` and `<dir>/run.json`; records sha256 of `report.json`, `run.json['mode']`, `run.json['judge']`, `cost_usd`, `totals` verbatim, `potential_bugs`, per-stage status map (`ok/failed/blocked/disabled`, stage loop `nl/pipeline.py:239`), `emit` summary counts (`nl/pipeline.py:564` print block). Mark every level-L0 result as model-validated (docstring `nl/pipeline.py:10-13`), never as proof of the source. `raises_guarantee: false`. Emitted tests listed as a count only; assure must not execute them. |
| **Exit codes** | Unchanged: 0 clean, 1 potential bugs, 2 preflight error or no `translation.json` (`nl/pipeline.py:543,575-576`). For assure no effect; `potential_bugs > 0` is `status: findings`; a crash/`failed` stage maps to item status only. |
| **Tests** | Existing `tests/test_nl_*.py`, `tests/test_assurance.py`, `tests/test_cli.py` unchanged and green (nl tests not run here; UNVERIFIED which need a model or Lean). Invariance tests 2-6 above with a fixture `artifacts/nl/<M>` holding minimal `report.json` + `run.json`. New: pointing `autoformalize=` at assure's own report dir yields `unavailable` with a "wrong schema" reason (guards the `run.json` collision). New: reading never mutates the source dir (compare tree hashes). |
| **Open** | Q-A1: show `cost_usd` in `summary.md` or only `run.json`? Q-A2: emit writes into the analysed repo's `tests/`; if assure later ran it, that conflicts with assure's source-stability check (`guarantee.py:60-61`), so this plan records only, never runs; confirm. Q-A3: reject a run without `--no-emit` as supporting evidence because it dirtied the source tree? |

## 4. `autoform regress --machine`

| | |
|---|---|
| **Writes today** | `cli.py:1226-1227` requires `--files`; `_regress` dispatches to `_regress_machine` (`cli.py:900-901`) after setting `out = <workspace>/artifacts/regression/<Module>` (`cli.py:898`). `_regress_machine` (`cli.py:1024-1049`) runs `scripts/machine_regress.py ... --out <out>/machine` and writes `<out>/runs.json` (refs and commits, `cli.py:1041-1044`). `machine_regress.py` writes `regression.json` and `regression.md` (`machine_regress.py:600-601`). `regression.json`: `schema_version=1`, `mode='machine'`, `target`, `abi`, `files`, `base`/`head` with image sha256, `functions`, `behavior_changes`, `verdict` in {`behavior-changed`, `incomplete`, `no-divergence-found`}, `scope` text (`machine_regress.py:583-598`, `machine_regress.py:53`). |
| **Semantics** | Each divergence is kernel-checked on SLEIGH-lifted code; "no divergence found is not equivalence" (`machine_regress.py:594-598`). A base-vs-head comparison, not a state of one commit. |
| **Recording** | `--supporting regress-machine=artifacts/regression/<Module>/machine`. Records sha256 of `regression.json`, `verdict` (copied as is), `len(behavior_changes)`, `len(notes)`, `target`, `base.label`/`head.label`, `schema_version`, verbatim `scope`. Assure analyses one revision, so the item stores the labels and must **not** be shown as if it described the assure revision alone. |
| **Exit codes** | Unchanged: 0 no divergence found, 1 at least one kernel-checked divergence, 2 build/link/lift failure (`machine_regress.py:661-664`; table `docs/running.md:759`, `128+N` for signals). `_regress_machine` prints the report path only for 0 and 1 (`cli.py:1045-1046`). For assure no effect: `behavior-changed` is `findings`, `incomplete` is `incomplete`. |
| **Tests** | Existing `tests/test_machine_regress.py` (7 passed here), `tests/test_machine_regress_faults.py`, `tests/test_regression.py` (14 passed, 1 skipped), `tests/test_cli.py` unchanged and green; compiling machine tests need a toolchain (`tests/test_machine_regress.py:55` skip guard on lake), UNVERIFIED here which skip. Invariance tests 2-6 with a hand-written `regression.json`. New: `behavior-changed` leaves `finish()` return 0 on an otherwise clean fixture. New: unknown `schema_version` yields `unavailable`, not a guess. |
| **Open** | Q-M1: require the head label to equal the assure source commit (`guarantee.json`'s `repository.commit`, `guarantee.py:201-202`), else mark `mismatched`? Q-M2: does the same-module-name constraint (`cli.py:1278`; regress uses one name for both revisions) matter for machine mode, which uses no Lean module? |

## 5. The Rust path

Two distinct things share this name.

```mermaid
flowchart TD
  C["autoform CLI"] -->|"assure on Cargo library<br/>cli.py:1334-1348"| RA["rust_aeneas.py --assure<br/>bypasses scripts/assure.py"]
  RA --> O["artifacts/pipeline/Module:<br/>summary.md, run.json, guarantee.json"]
  C -->|"regress --lang rust or auto-detected<br/>cli.py:902-903, 892, 964"| RR["_regress_rust (cli.py:995-1021)<br/>rust_regress.py --out out/rust"]
  RR --> O2["rust-regression.json / .md<br/>or rust-regress-error.json"]
```

### 5A. Rust assure (`rust_aeneas.py --assure`)

| | |
|---|---|
| **Writes today** | `cli.py:1334-1348` sends a Cargo library crate to `scripts/rust_aeneas.py --assure` and returns its exit code directly; **it bypasses `scripts/assure.py` entirely**. It writes into `artifacts/pipeline/<Module>/`: `summary.md` (`rust_aeneas.py:1835`), `run.json` and `guarantee.json` via `write_assure` (`rust_aeneas.py:1839-1870`), `conformance.json` and others (cleanup list `rust_aeneas.py:1367`). `run.json` has `language: "rust"`, `execution_status: "completed"`, `verification_complete` / `gaps`; `guarantee.status` is `verified-cases` or `unverified` (`rust_aeneas.py:1839-1870`). `execution_status` is `"completed"` even with gaps here, whereas `assure.py` uses `completed_with_gaps` (`assure.py:338`). |
| **Recording** | Nothing to record into assure.py: the Rust run *is* its own summary/run/guarantee triple. No change to the Rust writer; for a mixed report a reader may attach `--supporting rust-assure=artifacts/pipeline/<Module>` with `language: rust` and the guarantee status copied verbatim, labelled "different vocabulary". Recommended: do not do this for the same module directory (assure reading assure). |
| **Exit codes** | Unchanged: 0 completed and, with `--assure`, no hole/inconclusive/unproved case; 1 any gap; 2 tool or prerequisite missing or a stage failed (`rust_aeneas.py:35-36`, `:1660`). |
| **Tests** | `tests/test_rust_aeneas.py` unchanged; UNVERIFIED here (needs Charon/Aeneas/Lean). Add a schema test asserting the Rust `run.json` keys the reader depends on. |
| **Open** | Q-R1: bring Rust assure to the same `execution_status` / status vocabulary as `assure.py`? That changes a documented output; out of scope. |

### 5B. Rust regress (`scripts/rust_regress.py`)

| | |
|---|---|
| **Writes today** | `cli.py:902-903` routes `regress` with `--lang rust` (or auto-detected Cargo library at base, `cli.py:892`, `_cargo_library_at` `cli.py:964`) to `_regress_rust` (`cli.py:995-1021`), which runs `rust_regress.py --out <out>/rust` and writes `<out>/runs.json`. The script writes `rust-regression.json`, `rust-regression.md` (`rust_regress.py:358-360`) or, on tool failure, `rust-regress-error.json` (`rust_regress.py:188-196`); stale copies of those three are deleted first (`rust_regress.py:183-185`). Report fields: `cases` counts, `control`, `regressions`, `behaviour_changes`, `assumptions`, `sandbox` (`rust_regress.py:330-347`). Per-case verdicts `unchanged`, `regression`, `behaviour-change`, `inconclusive`, plus `unstable` and `not-comparable` counts (`rust_regress.py:123-140`, `:362-367`). |
| **Recording** | `--supporting regress-rust=artifacts/regression/<Module>/rust`. Records sha256 of `rust-regression.json`, `cases` counts, `len(regressions)`, `len(behaviour_changes)`, `control.flagged`, `assumptions` verbatim, base/head labels. If `rust-regress-error.json` exists the item is `failed` with its `name`/`message`. Native-only functions are "reported, never called a regression" (`rust_regress.py:339-340` assumptions); copy that sentence. |
| **Exit codes** | 0 no findings, 1 any regression or behaviour change (`rust_regress.py:372`), 2 on `RustPathError` (`rust_regress.py:196`). `cli.py` passes 0/1/2 through, printing the report path for 0 and 1 (`cli.py:1017-1018`). For assure no effect. |
| **Tests** | `tests/test_rust_regress.py` (6 passed, 2 skipped here) and `tests/test_rust_aeneas.py` unchanged; add the invariance trio and fixtures for `rust-regression.json` and the error file. |
| **Open** | Q-R2: same base-vs-head pairing question as Q-M1. Q-R3: highlight `unstable` / `not-comparable` counts (functions excluded from verdicts) so "no regression" is not over-read? |

## 6. Cross-cutting exit-code policy

| Source | Its own exit | Effect on `assure` exit | Where recorded |
|---|---|---|---|
| formalize | 0/1/2 (`harness/cli.py:18`) | none | `run.json` `supporting_evidence[]` |
| autoformalize | 0/1/2 (`nl/pipeline.py:543,575`) | none | same |
| regress --machine | 0/1/2 (`machine_regress.py:661-664`) | none | same |
| Rust regress | 0/1/2 (`rust_regress.py:196,372`) | none | same |

`assure` stays `1 if issues else 0` (`assure.py:411`) and `2`/`128+N` on driver failure or interrupt (`assure.py:445`). `docs/running.md:757-771` remains the exit table and needs one sentence when this lands ("supporting evidence never changes this").

## 7. Tests that prove "no regression" for the whole change

Baseline on the current tree (this branch, before any change; each run with `-x`, none failed): `test_assurance.py` + `test_harness.py` together 102 passed, 2 skipped; `test_cli.py` 14 passed; `test_machine_regress.py` 7 passed; `test_rust_regress.py` 6 passed, 2 skipped; `test_regression.py` 14 passed, 1 skipped. Must be identical after.

New tests (write first, watch them fail, then implement), in `tests/test_assurance_supporting.py`:

1. Golden invariance: for each of the four kinds, `finish()` with a supporting item has the same return value, `guarantee.json` bytes, `issues`, `execution_status`, `verification_complete`, `guarantee_status` as without.
2. `supporting_evidence` absent and `summary.md` byte-equal when no `--supporting` given.
3. No supporting item is ever in `stages` or in `evidence_sha256`.
4. Adversarial items: producer report claims `verified_scoped`, `PROVED`, or `verdict: no-divergence-found` while the assure guarantee is `unverified`; assure stays `unverified` and returns 1.
5. Reader robustness: missing, empty, FIFO, huge, deeply nested, wrong-schema, symlink-out inputs; none raises, none follows a symlink outside the given directory.
6. `--supporting` with an unknown kind is a usage error (`parser.error`, as at `assure.py:423-426`), exit 2, before any stage runs.
7. Signal path unchanged: extend the interrupt tests (`tests/test_assurance.py:77-134`) with a supporting item; same issues.
8. Docs test: `docs/running.md` and `docs/cli.md` mention the option (T10's drift guard).

## 8. Consolidated open questions for the owner

| # | Question |
|---|---|
| Q1 | Should `autoform assure` forward `--supporting` (change at `cli.py:1352-1355` and the parser) or stay a script-level option first? The CLI's separate Rust branch never reaches `assure.py` (`cli.py:1334-1348`), so the option would be silently ignored there unless handled. |
| Q2 | Ever an opt-in gate (`--fail-on-supporting findings`)? This plan says no for now; it would change the meaning of exit 1. |
| Q3 | Wrapper interaction: `main()` wraps the job in `RepositoryRun` (`assure.py:427-429`). How `RepositoryRun.execute/finish` compose per-repository summaries (`repository-summary.json`, `assure.py:206`) was not read in depth; UNVERIFIED whether a supporting section belongs per child run or only at the top. |
| Q4 | Where do recorded runs' artifacts live when the workspace is cleaned (`cli.py:864` `_discard_previous_report` removes only `artifacts/pipeline/<Module>` files)? Should assure copy small reports under `artifacts/pipeline/<Module>/supporting/` so `run.json` hashes stay verifiable? |
| Q5 | Revision pairing for the two regress kinds (Q-M1, Q-R2). |
| Q6 | Vocabulary: `verified-cases` vs `verified_scoped` and `completed` vs `completed_with_gaps` (Section 5A) differ between the two assure implementations. |
| Q7 | Reflect supporting evidence in `scripts/sacm.py`'s assurance argument (`assure.py:284-286`)? This plan says no (not a guarantee input), and T5 is changing how sacm reads `guarantee.json`; coordinate before touching either. |
