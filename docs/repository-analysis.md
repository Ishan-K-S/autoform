# Repository analysis

One command analyses a repository: the CLI pins the checkout revision, inventories the
selected directory, and chooses the available source adapters from the files actually
present. Each language job runs sequentially against the original checkout; results land
in a parent report with per-language child modules, and the command returns `1` while
gaps remain.

```sh
autoform https://github.com/OWNER/REPOSITORY.git
```

```mermaid
flowchart TD
  U["repo URL"] --> P["pin checkout revision"]
  P --> I["inventory selected directory"]
  I --> R["route by language"]
  R --> J1["Python job"]
  R --> J2["Java job"]
  R --> X["unsupported (e.g. Scala):<br/>unresolved gap"]
  J1 --> C["child certificate"]
  J2 --> C
  C --> PR["parent report + guarantee.json"]
  X --> PR
```

## Adapters and jobs

- Adapters exist for specific extensions of Python, C/C++, Java, Go, JavaScript,
  TypeScript and Kotlin. Adapter availability does not establish complete language
  semantics. Scala and other unimplemented languages remain explicit gaps; no language is
  silently substituted for another.
- Each job uses the original checkout for imports, headers, tests and build context;
  files are not copied into a reduced tree.
- Jobs run sequentially in one workspace because proof builds and mutation restoration
  share state. Concurrent installed CLI commands need separate workspaces; a workspace
  lock rejects overlap before prior evidence is changed.
- For each supported language the workflow attempts native comparison and proof
  generation for its represented functions. One failed language job does not prevent
  later ones. Unsupported-only and empty trees still produce an inventory and an
  unverified report. Checkout/network failures are reported before analysis and do not
  masquerade as an empty tree.

## Reports

Report directory: `.autoform-work/artifacts/pipeline/Translated` by default;
single-language results retain the existing report paths. Unsupported languages count
toward routing: a Python-and-Scala repository receives a parent report and a Python
child, with Scala's files and requirements retained as unresolved. Mixed-language runs add
child modules such as `TranslatedJava` and `TranslatedPython`, linked from the parent.

| file | contents |
|---|---|
| `inventory.json` | every discovered file, content hashes, language classification, unsupported extensions, special files, scan errors and explicit exclusions |
| `source-coverage.json` | which inventoried files have an exported AST entry, which are absent or unsupported, and changes observed after execution |
| `repository-summary.json` | child results, exact property routing and remaining gaps for a mixed-language or unsupported-only run |
| `guarantee.json` | the exact status and evidence references; a repository report retains child certificates without promoting their claims to whole-repository proof |

### Inventory rules

- Hashes regular files without following symlinks or reading special files.
- Explicit exclusions: VCS metadata (`vcs_metadata`); caller-named paths such as the
  active output workspace (`caller_excluded`); the Gradle/Maven build products and test
  sources below.
- A supported file larger than the per-file cap (`AUTOFORM_MAX_FILE_BYTES`, default
  16 MiB, `0` = none) stays in `files` as unsupported and is listed under `excluded` as
  `max_file_bytes`.
- File presence in an AST does not show that every function parsed successfully. Export
  truncation and the lack of an independent compiler function census remain visible.
- Files outside the selected directory, including external dependencies, are outside the
  inventory.
- Native execution runs in the worker sandbox (no network, writes only under its work
  directory; `native-build.json` records the mechanism), which is not a container and
  limits no CPU or memory.

### Gradle and Maven projects

A directory holding `settings.gradle[.kts]`, `build.gradle[.kts]` or `pom.xml` makes its
subtree a JVM build tree. Inside one, the inventory excludes, each under `excluded` with
its reason:

| excluded paths | reason |
|---|---|
| `.gradle/`, any `build/` or `target/` outside `src/` | `build_output` |
| `generated/`, `generated-src/`, `generated-sources/` | `generated_code` |
| test source sets such as `src/test`, `src/testFixtures`, `src/integrationTest` | `test_source_set` |

The frontend still parses the whole tree, so functions it exported from those paths are
dropped from the model under the same reasons and listed in `selection.json`;
`autoform source` does the same when the analysed directory is a Gradle/Maven root.
`inventory.json`'s `layout` names the build systems, the directories holding a build
file, and the remaining `src/<set>/{java,kotlin}` source roots, so a multi-module project
needs no `--subdir`. To model a test source set itself, select it with `--subdir`, below
the build file. The Java oracle samples static methods with random inputs; it does not
run the project's JUnit tests. `tests/test_repository_layout.py` pins all of this on the
multi-module fixture in `tests/fixtures/jvm_multimodule/`.

## Properties and result

- Requirements in `autoform.properties.json` or `--properties` are frozen before source
  execution. Mixed-language routing requires each exact subject to appear in a fresh
  child model. Unmatched or ambiguous requirements remain unresolved; a claim is never
  dropped merely because its language is unsupported. Source/configuration changes or
  changes to an earlier child's evidence invalidate its eligibility for the current
  repository result.
- The overall command returns `1` when gaps remain. Child `verified_scoped` results
  describe their recorded inputs or supplied propositions. Full source equivalence,
  behavior across language boundaries and absence of arbitrary bugs remain unproved.
- The lower-level `autoform source` / `autoform.sh` entry point still performs one source
  translation; use the URL or `autoform assure` workflow for repository-wide dispatch.
