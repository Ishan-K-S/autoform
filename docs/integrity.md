# Artifact integrity: checking that we measured the program we think we measured

Every claim here is a statement about an artifact: `ast-<M>.json`, `Autoform/Generated/<M>.lean`, `ledger-<M>.json`, `conformance.json`. Kernel-checked proofs and real oracles are worthless if the artifact under test is not the one you believe it is. That failed repeatedly, in ways nobody guessed in advance; each check below is named after the incident that motivated it.

```mermaid
flowchart LR
    SRC["source tree"] --> EXP["exporter<br/>export_ast.sc"]
    EXP --> AST["ast-M.json<br/>(tracked)"]
    AST --> REN["render<br/>Generated/M.lean"]
    REN --> LED["ledger-M.json"]
    REN --> CONF["conformance.json"]
    MAN["artifact-manifest.json<br/>pins AST + render hashes"] -. "check_render.py" .-> AST
    MAN -. "check_render.py" .-> REN
    LED -. "check_docs.py" .-> DOC["documented figures"]
    EXP -. "check_provenance.py" .-> AST
    GUARD["integrity_guard.sh<br/>mutation guards"] -. "dirty / marker" .-> REN
```

Dotted edges are the checks, plus the concurrency guards (`integrity_guard.sh`, `synth_specs.py`).

## The rule underneath all of it

> A metric computed from the same artifact it describes will flatter itself.

Stated in `STRATEGY.md` §17 and re-derived the hard way in §19, §27, §30, §31, §33 and §34. The only things that have ever refuted one of this project's claims are **execution** and **an independent recomputation**. No amount of care inside a single artifact substitutes for either.

## What is tracked, and why

The AST is the source for a generated module; `artifact-manifest.json` pins input and output hashes. Most renders are untracked build products. Tracked renders: `CMath`, `Cachetools`, `LinuxLibSample`, `V8BaseSample`, `SC`. Check the inventory with `git ls-files 'Autoform/Generated/*.lean'`; never edit a render by hand.

AST-first storage was decided on 2026-08-19. The history below explains the policy; the actual tracked exceptions and import graph still determine what a build and audit check.

```mermaid
flowchart TD
    I1["Mutant survives 4 commits"] --> P1["Old policy: track the render,<br/>byte-compare"]
    P1 --> I2["git add -A commits<br/>21 MB + 6 MB renders"]
    I2 --> P2["2026-08-19: track the AST,<br/>re-render, check hashes"]
```

**The incident that set the old policy.** A mutation-gate mutant reached git and survived four commits. `_DefaultSize.__getitem__` returned `0` where the cachetools docstring says *"a constant size 1 for any key"* and `ast-Cachetools.json` says `int 1`:

| commit | value | |
|---|---|---|
| `051f950` | `int 1` | correct |
| `3898d6c` | `int 0` | mutant enters history |
| `7abf59f`, `9d3e6a3`, `d5f2333` | `int 0` | inherited by commits that never touched the file |
| `919ab2f` | `int 1` | self-healed |

**Every proof about that module still passed, because a mutant is a perfectly well-typed program.** Separately, a concurrent pipeline left the module and the AST 30 functions apart (238 against 208). Neither is visible from anything derived from the module; both are visible to an independent re-render. That argument is still correct and `check_render.py` still rests on it.

**The incident that reversed it.** A `git add -A` during a merge committed `Autoform/Generated/Ansible.lean` (21 MB) and `LinuxLib.lean` (6 MB); a 35 MB generated module went in the same way earlier. Cleaning up forced the question the first incident had obscured: *what does tracking the module buy, given the AST is tracked?*

For a fixed renderer and module name, rendering the same AST is deterministic. Tracking a large render duplicates derivable content and creates another place where a mutation can persist unnoticed. Keeping only the AST makes the input diff the review target. Local renders can still be mutated, so every materialization must be checked against the reviewed input and renderer.

**Build and replay scope.**

- The root import graph reaches generated `CMath`, `Cachetools`, `LinuxLibSample`, `V8BaseSample` and `V8Base`. CI materializes `V8Base` from its tracked AST before the root build; the other imported renders are tracked. A clean clone therefore needs that rendering step before a full `lake build`. An audit of a root module reaches its imports, not every Lean file in the directory.
- The installed CLI has a separate root, `Autoform.Runtime`. Its only generated corpus dependency is `Cachetools`, reached through `Autoform.Contracts`. The historical corpus proofs belong to the repository build and release gate.
- `Autoform/SpecsGen/V8Exp.lean` and `V8Exp2.lean` are tracked but outside the root import graph; a root replay alone provides no replay evidence for those files.

**Input availability.** `ast-V8Base.json` is tracked. Until 2026-10-10 the manifest also promised `Ansible`, `LinuxLib` and `LinuxCrypto`, whose AST bytes were never tracked: each entry pinned a digest and an out-of-tree path (`/tmp/final-<M>.json`) that no clone, and by then no machine, could resolve. `check_render.py` reported all three `UNVERIFIABLE` on every run and CI carried an allow-list naming them.

A hash and a path do not make an input available, nor establish its source revision or extraction history. Re-exporting today would not help:

| Corpus | Old AST size |
|---|---|
| `Ansible` | 137 MB |
| `LinuxLib` | 22 MB |
| `LinuxCrypto` | 19 MB |

All far too large to track. Their source revisions were never recorded (Ansible "2.22.0.dev0", an unnamed kernel tree). `cartographer/export_ast.sc` has also changed since, so a fresh export from any tree is new evidence, not a reproduction of the pinned artifact.

**Those three entries were removed from `artifact-manifest.json` and the CI allow-list with them.** What remains of each corpus is what was always there: `docs/evidence-<M>.md` and the committed `core-oracle-<M>.json` / `evidence-<M>.json`, which are dated measurements of an artifact the repository no longer pins and cannot recompute. They are kept as history and say so at the top. A future re-land of any of them is a new corpus: a recorded source revision, a tracked AST or a committed, digest-checked re-export in CI, a provenance record, and new numbers. `LinuxLibSample` (7 functions extracted from the old `ast-LinuxLib.json`) is tracked and unaffected.

`LinuxLcm` (Linux `lib/math/gcd.c` + `lcm.c`) was re-landed the same day from the kernel tag `v7.2` (commit `8d3ae59288f1`); `provenance/ast-LinuxLcm.json.prov.json` names the sparse checkout and the exact command, and the kernel units compile outside Kbuild through the `jump_label.h` shim `scripts/source_context.py` documents.

`Autoform/Generated/SC.lean` has neither a tracked AST nor a manifest entry and is outside both import graphs. `check_render.py` cannot establish its derivation, and root replay does not check it. That gap must remain explicit.

## `artifact-manifest.json`: the identity of both halves

One entry per module: `ast_sha256`, `ast_bytes`, `render_sha256`, `render_bytes`, `ast_tracked`, and for the untracked-AST corpora an `ast_hint` path and a `provenance` note. It is written by `scripts/check_render.py --record`, which should only ever be run *after* reviewing the change it is about to bless. Re-recording a hash you have not looked at converts this file from evidence into a rubber stamp.

The recorder currently derives `ast_tracked` from a root-level file's existence, not Git's index. Check actual tracking with `git ls-files`; do not use that field alone as evidence that an input will be present in a clean clone.

## `scripts/check_render.py`: three claims that can still be false

Untracking the module did not turn this check into a no-op; it made it check different things, each independently falsifiable.

```mermaid
flowchart LR
    A["ast-M.json"] -->|"1 sha256 = recorded?"| H1["AST integrity"]
    A -->|"render"| R["fresh render"]
    R -->|"2 sha256 = recorded render hash?"| H2["Render stability"]
    R -->|"3 byte-identical to working-tree module?"| H3["Local materialisation"]
    R -->|"--typecheck: lake build Autoform.Generated.M"| H4["Kernel accepts it"]
```

1. **AST integrity**: `sha256(ast-<M>.json)` equals the recorded hash. Catches changes to the input independently of changes to a materialized module.
2. **Render stability**: `sha256(render(AST))` equals the recorded render hash. This is what byte-comparing against the tracked module bought (the pinned identity of the artifact every downstream number describes) without the megabytes and without the write channel. A renderer change that silently alters output is caught here.
3. **Local materialisation**: if the module exists in the working tree, it must be byte-identical to the fresh render. The original mutant check, now over a working tree instead of an index.

With `--typecheck` it materialises the render and runs `lake build Autoform.Generated.<M>`: the claim that the AST renders to a program the Lean kernel accepts. Weaker than "the committed module is correct", stronger than "the bytes match", and checked against the toolchain rather than a hash we wrote ourselves.

```bash
scripts/check_render.py                    # manifest modules and local ast-*.json files
scripts/check_render.py --typecheck V8Base
scripts/check_render.py --record LangGo    # only after reviewing the change
```

| Exit | Meaning |
|---|---|
| `0` | all verified |
| `1` | a mismatch |
| `2` | nothing checkable at all |
| `3` | some verified and some **UNVERIFIABLE** |

A missing AST, a missing manifest entry or a failed render is reported with a reason and a non-zero exit: this check must never pass by having stopped looking.

**Resolving drift.** Run the checker for the current verdict; review a fresh render against the old bytes before recording new pins. Header changes and executable-dialect changes need different evidence; successful elaboration alone does not establish source equivalence. Regenerate through the renderer, rebuild affected imports, rerun native comparisons where semantics changed, and repeat the proof, mutation and fresh replay checks. A missing corpus or mismatched render stays a release blocker throughout.

**Still in history.** Untracking removes these blobs from the *tip*, not from the object graph. Historical generated modules remain reachable from old commits and would need a history rewrite and a force-push to clear, which needs the repository owner's explicit consent and has not been done.

## `scripts/check_docs.py`: do the documented figures match the artifacts?

**Incident.** Three documents quoted three different verifiable-core numbers (45, 45 and 74) while the ledger said 69. None were current. Nothing checked, so nothing complained.

**Second incident, in the checker itself.** The first version passed 5/5 while the numbers were wrong, because it compared the docs to a *stale* ledger. Docs and artifact agreed perfectly and neither was true. **Comparing two things that drift together only proves they drift together.**

**The check.** Each documented figure is bound to the artifact field it quotes, and independent artifacts are cross-checked against each other: the ledger's `functions` must equal the number of functions in the AST it was computed from. It reports:

| Condition | Report |
|---|---|
| figure disagrees with its artifact | names the correct value |
| two artifacts disagree | names which is stale |
| **a pattern that no longer matches at all** | the failure where a document is restructured and the check silently stops checking |
| absent input | a failure, not a skip (exit 2 when nothing is stale; exit 1 when any figure is stale). The cross-artifact check went quiet on a fresh clone for exactly this reason |
| artifact CI does not regenerate (the `OPTIONAL` rows, e.g. `ledger-Django.json`) and absent | an `UNBOUND` line naming the documented number: checked exactly like the others when the artifact is on disk, never silently passed when it is not |

Negative-tested in both directions. A checker that has only ever passed has not been tested.

## Concurrency: `build_stable`, `mutation_in_progress`, `measurement_basis`

**Incident.** `scripts/differential.py` wrote its harness to a hardcoded `/tmp/autoform_diff.lean`. With several processes running it, they overwrote each other mid-run, so a run could report conformance **for another process's program**. Every scratch path now lives under one `mkdtemp`, and the harness copies the compiled `Lang` tree and the generated `.olean` into a private directory with `LEAN_PATH` pointed at it, so a concurrent rebuild cannot change the program mid-run.

**Incident.** The mutation gate rewrites `Autoform/Generated/<M>.lean` in place. A conformance run taken during a mutation reports divergences that are artifacts of the mutant. `conformance.json` now carries `build_stable` and `mutation_in_progress`, and `scripts/synth_specs.py` refuses to run (exit 3) against a subject that:

- is git-dirty,
- carries a `.mutate-backup` sibling, or
- contains a `__mutated` marker.

`--allow-dirty-subject` overrides all three.

**Marker-based detection is not sufficient on its own.** A one-line value mutation (`.int 0` to `.int 1`) carries no marker. The git-dirty check catches that class, which is why all three conditions are tested rather than the most obvious one.

**Getting out of a stranded mutation.** The `.mutate-backup` marker is written before the first mutant and removed by `mutate.py`'s restore path on exit, including on Ctrl-C.

```mermaid
stateDiagram-v2
    [*] --> Clean
    Clean --> MutantLive: "marker written, first mutant"
    MutantLive --> Clean: "restore path (exit, Ctrl-C, SIGTERM, SIGHUP)"
    MutantLive --> Stranded: "SIGKILL or dead machine"
    Stranded --> Clean: "mutate.py file --recover"
```

- Until 2026-11-13 the restore path ran only for `KeyboardInterrupt`: a `kill`, a CI cancel or a closed terminal (SIGTERM, SIGHUP) ended the process with the mutant on disk and the marker set. The next run refused to start and `differential.py` kept reporting `mutation_in_progress`, with no documented way out short of hand-copying the backup.
- `mutate.py` now routes SIGTERM and SIGHUP through the same restore path. `scripts/mutate.py <file> --recover` handles what that cannot (SIGKILL, a dead machine): it copies each `<file>.mutate-backup` back over its file, removes the marker, and exits 0, or 1 when there is nothing to recover.
- In both cases any `.olean` produced while the mutant was live is suspect; rebuild before trusting the tree.

The report's `status` also stopped conflating two different ends to a run. After the last mutant the original source is rebuilt, bounded by `--restore-timeout` (default: three times `--timeout`, because the restore rebuilds the whole umbrella from a cold cache while a `--targeted-parts` mutant never did).

| `status` | Meaning |
|---|---|
| `RESTORE_FAILED` | the build returned non-zero without timing out: the restored source does not compile, the alarming case |
| `RESTORE_TIMEOUT` | the build did not finish inside the bound: the source is restored and every theorem verdict stands, but the tree's build state is unverified until `lake build <spec-module>` is run |

Neither lets the gate exit 0, and both leave `restored_build.exit_code` non-zero, so `scripts/sacm.py`, `guarantee.py` and `security_specs.py`, which already refuse a report whose restore build did not pass, need no change; `restored_build.timeout_s` and `restored_build.status` are additions.

**Incident.** The differential harness stopped skipping varargs functions. Conclusive cases went from 2 to 14 (seven times more of the artifact actually checked) while the headline rate fell from 100% to 64%. Quoting the rate alone would have read as a regression when it was a large improvement. `conformance.json` now records `measurement_basis`, and rates from different bases must not be compared.

## The tracked ASTs predate the character-literal fix

`check_render` asks whether a committed module is the render of its committed AST. Nothing asks whether the committed **AST** is what today's exporter would produce, and there is a case in the tree where it is not.

`cartographer/export_ast.sc` used to parse `'0'` as the integer `0` rather than the codepoint `48` (docs/languages.md item 8, found by the differential oracle against the JVM). Every `ast-*.json` in this repository was exported before that fix, so any containing a digit character literal encodes the old, wrong value. The renders, recorded hashes and generated specs are all consistent *with those ASTs*, so every gate stays green: the artifacts agree with each other, and the thing they agree on is stale. That is the failure mode this file exists for, one level up from where the checks currently look.

Re-exporting is not a local change. The large corpora's ASTs are deliberately not in git (their sources and CPGs are not either), so a re-export has to be done from the original corpora and landed together with fresh renders, re-recorded manifest hashes and regenerated specs, and any spec whose truth depended on the old literal value will legitimately change. Until then, treat a tracked AST as evidence about the exporter that produced it, not about the exporter in the tree.

### Re-exporting today would cost more coverage than the staleness costs

**CHANGED (2026-10-09): re-landed.** The condition this section set ("closing the Python gaps the new labels name") was met and `ast-Cachetools.json` was re-exported on the current exporter (`provenance/ast-Cachetools.json.prov.json`, with `exporter_sources`), so the measurements below describe the September exporter and are kept as the record of why the re-land waited.

What the re-land found, in the order it found it:

- The re-export breaks 11 declarations, not 98:
  - `BuiltinBase.lean`: allocation identity is qualified now;
  - `Contracts.lean`: `methodkey_refines` is retired because `hashkey` is read through the module object at call time;
  - `Specs/CachetoolsSpec.lean`: the accessor theorems name their receiver's class, `_Link`'s writes land in slot storage keys, and the `_Item.__lt__` pair is retired behind `functools.total_ordering`.
- The conformance oracle first compared 40 calls instead of 245 because class metadata made `Cache(collections.abc.MutableMapping)` an unresolved hierarchy and the oracle refused every such receiver. The external-base contracts ([contracts.md](contracts.md), "External base classes") and the `__getattr__` miss-only hook brought it to **94 agree / 0 diverge / 133 inconclusive on 227 cases**, every inconclusive a named gap.
- The rest of the 534 September cases were receivers of test-defined subclasses (`TTLTestCache`, `Timer`), which the old artifact compared only because it carried no class metadata to refuse them with; the smaller number is the honest one.
- Hole-free went 207 to 204 of 209: the five new holes are `collections.OrderedDict()` / `weakref.WeakKeyDictionary()` allocations the exporter now declines to model (`class-construction:unresolved-lexical-identity`), which it used to allocate as opaque objects.

The obvious remedy (re-export and land fresh artifacts) was tried against `ast-Cachetools.json` and **should not be applied**, not because it is hard but because of what it produces. Measured on cachetools v7.1.7 (the revision identified above) with the pinned Joern and the committed exporter:

| | committed AST | fresh export |
|---|---|---|
| holes | 26, across 25 functions | **134, across 111 functions** |

86 functions that currently translate would become holes. The growth is entirely in labels that did not exist when this artifact was made:

| Label | New holes |
|---|---|
| `call:python-defaults` | 53 |
| `control:TRY-exception-representation` | 27 |
| `call:python-receiver-signature` | 24 |
| `function:python-default-evaluation` | 9 |
| `op:raise-cause` | 6 |

**None of that is a bug.** Each is the exporter declining to model a Python construct it cannot model faithfully (default-argument evaluation, the receiver signature of a method, the representation of a caught exception) and holing it instead of guessing. That is the design commitment working as intended. But the current exporter is substantially more conservative about Python than the one that produced the tracked corpus, so re-exporting trades a stale artifact for a much emptier one.

The proof obligations follow the coverage. Landing the fresh export breaks 98 theorems: 2 in `Autoform/Contracts.lean`, 22 in `Autoform/Specs/CachetoolsSpec.lean`, 74 in `Autoform/SpecsGen/Cachetools.lean`. The `SpecsGen` file regenerates, and a handful of the others are mechanical: a `signatureRejected` side condition that `signatureRejected_legacy` used to discharge, and one genuine domain correction (`methodkey` requires `self`, so `fun _ => True` is no longer its domain). The rest are not fixable at all: they are theorems about functions that have become holes, and the honest form of such a "fix" is deletion.

So the staleness recorded above stands, and stands *deliberately*. A tracked AST is evidence about the exporter that produced it; replacing it today would produce a different, worse artifact rather than a refreshed one. What would make re-export the right move is closing the Python gaps the new labels name: then the fresh export would dominate the stale one on both counts, and the theorems would survive it. Until then, re-export is a coverage regression wearing the costume of an integrity fix.

### Provenance: the guard that was switched off

`scripts/provenance.py record` writes `exporter_sha256` (the hash of the `.sc` that produced an AST) next to `joern_version`, and its docstring calls that the field that "earns its keep without any CPG at all". But nothing invoked it, so `provenance/` held one `unattributed.json` and every AST in the tree was unattributed. The field that would have flagged this exporter change as a reason to re-export was never written.

`autoform.sh` stage 3 now records it, so ASTs produced from here on are attributed. That does **not** retroactively attribute the ones already committed: they remain unattributed, which is now itself the signal that they predate the fix.

`scripts/check_provenance.py` **is now a required CI gate**, which it could not be while it exited 1. Three artifacts were violating it:

- `ast-Cachetools.json` and `ast-V8Numbers.json` had been regenerated since their baseline entries were written, so their digests no longer matched and the entries had stopped applying;
- `ast-V8Base.json` was in neither the baseline nor `provenance/`, an omission rather than a signal.

One of the three was closed with evidence rather than with a digest bump. `ast-Cachetools.json`'s source tree was previously "not identified anywhere in the repository"; it is now identified as **cachetools v7.1.7**, the only release predating the 2026-08-22 regeneration, because a fresh export of that tag reproduces its exact 209-entry `(name, file)` set across all five modules. It still DIFFERS in the bodies, for two separable reasons:

- today's exporter emits six per-function keys the artifact has no trace of (`paramTypes`, `paramIntegerTypes`, `pythonSignature`, `returnType`, `returnIntegerType`, `sourceName`);
- after discounting those, 105 of 209 entries still differ.

So the artifact predates exporter work considerably larger than the character-literal fix, and re-exporting would produce new evidence rather than reproduce the old artifact.

The other two are recorded honestly as the weakest class of entry in the file: they name the commit that produced or changed the artifact and nothing about the tree it came from. A V8-sized C++ corpus cannot be identified by matching a fresh export the way cachetools was. **The gate passing does not mean every AST is attributed.** When it first became a gate it reported 0 of 14 attributed, with all 14 named. As of 2026-11-13 the tree tracks 24 `ast-*.json`: 18 have a `provenance/ast-<M>.json.prov.json` record (counted from that directory) and 6 are named in `provenance/unattributed.json` (CMath, LinuxLibSample, Sample, Stress, V8Base, V8Numbers). `scripts/check_provenance.py` prints the current split on every run; that line, not this paragraph, is the figure to quote. What the gate prevents is a *new* unattributed artifact, and a regenerated one silently keeping an entry that no longer describes it.

## Two failure shapes worth naming

**A true fact adjacent to the failure is the most convincing wrong explanation available.** Five divergences were attributed to a real Core gap (`_HashedTuple`), then "corrected" to mutation contamination on the evidence that the decl was in the mutation list, which proves it *was mutated*, not that it *caused those divergences*. Both accounts were right about different runs. Two reports of the same *count* are not reports of the same *event*. See §33 and §34.

**"The last divergence was the apparatus" is a prior, not a verdict.** Applied reflexively it produced a wrong correction to a right finding.

## Running them

Repository CI runs these integrity checks as required gates. The package's release workflow requires that repository CI before publication. `assure.sh` delegates to `scripts/assure.py`, which builds evidence for the selected source and module; it does not run the repository-wide historical render or documentation checks. A successful scoped run therefore does not establish release readiness.

```bash
scripts/check_render.py && scripts/check_docs.py && scripts/check_provenance.py
```
