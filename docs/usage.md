# Using autoform

Install first: [install.md](install.md). Then:

```sh
autoform doctor
autoform https://github.com/OWNER/REPOSITORY.git
autoform --workspace ./proofs source /path/to/source MyProject
autoform --workspace ./proofs machine /path/to/executable MyBinary
autoform --workspace ./proofs regress /path/to/checkout MyProject --base v1.2.0 --head main
autoform --workspace ./proofs regress /path/to/checkout MyProject --base v1.2.0 --machine --files lib/lcm.c lib/gcd.c
```

`regress` runs the pipeline at two commits of one repository and reports what could be
proven at `--base` but not at `--head`: functions that now hole, theorems that no longer
hold, recorded runtime cases that now diverge, and cases with identical inputs whose
proven outcome changed (`docs/running.md` §2). With `--machine` it compiles the listed
files at both commits, searches for inputs where the two versions return different
values, and kernel-checks each divergence on the SLEIGH-lifted machine code.

The package bundles the Lean library, Joern exporter, proof tools and examples.
`autoform setup` installs Lean/elan, Joern and, if you have none, a JDK; Git and the compilers or
runtimes of the languages you analyze (`cc`, Java, Go, Node, ...) stay yours (`autoform doctor` says which).
Each workspace holds its own build cache and evidence; installed package files stay
read-only. See [pip installation and CI releases](packaging.md).
`doctor` checks tool availability and validates Lean and Joern against the versions
pinned in this package, returning `1` if a required tool is missing or mismatched.
It does not run the release checks.

A Git URL inventories the repository and runs supported source languages through
translation, native comparisons, proof generation, mutation checks and independent
proof replay. Mixed-language repositories receive separate language results and a
combined report. Unsupported and unparsed files remain visible in the file inventory;
an unsupported-only repository receives a gap report with no proof claims.
Use `--ref <commit-or-tag>` to select a revision and `--subdir <path>` to select
part of a repository. The exact checkout commit is recorded automatically.
A repository cloned from a URL is deleted when the run ends; the recorded commit, not
the temporary path, is what makes the result reproducible. Pass `--keep-checkout` to
retain it under `<workspace>/sources/` for inspection. A source directory you supply
yourself is never deleted.
Each assurance stage has a two-hour deadline; `--stage-timeout SECONDS` changes it.
Timed-out stages retain their logs and withhold verification.
`.autoform-work/artifacts/pipeline/Translated/guarantee.json` states the proved properties, recorded
input cases, assumptions, and evidence hashes. It does not guarantee that arbitrary
software is bug-free; failed or unsupported checks produce an explicit gap report.
The assurance command returns `1` for unresolved gaps. Inspect `run.json` alongside
the scoped certificate: a certificate can verify particular properties while the
broader assurance case still has gaps.
See [repository analysis and language routing](repository-analysis.md) for the
inventory, per-language evidence, source stability and remaining capability limits.

Supply independent security requirements in `autoform.properties.json` at the root
of the selected source directory, or override them with `--properties properties.json`.
The tool attempts those Lean propositions, checks their dependence on the selected
functions, runs mutation checks and independently replays the proofs. Quantified
claims retain their stated domain; failed proof attempts remain open obligations.
See [security properties and the runnable ownership example](security.md).

`autoform formalize <Module>` infers the properties instead of requiring them. It
generates candidate claims over a translated module, lets a
[SemIf (OpenJev)](https://github.com/TheoLeeCJ/SemIf-OpenJev) typed-decision judge choose the
intended and most useful ones, checks them in the Lean kernel, and repairs refuted claims
from their counterexamples. The judge ranks and classifies; only the kernel sets a status.
See [the formalization harness](harness.md).

`autoform autoformalize <src> [Module]` goes from code to English to kernel-checked proofs. By
default, a language model writes a Lean model of each Python function, and the model is
validated against real executions and a second translation (level L0). `--deep` uses the Joern
translation instead. `--deep-too` runs both and tries to prove each model equal to the deep
translation (level L1). Refuted statements whose English came from docs or tests are
reported first. See [autoformalize](autoformalize.md).

From a checkout, the original entry points remain available:

```sh
./autoform.sh <source-dir> [ModuleName]   # translate + native conformance + kernel proofs
./assure.sh   <source-dir> <ModuleName>   # the above, plus audit, mutation gate, SACM case
./autoform.sh --machine <binary> <ModuleName> # machine semantics + coverage report
```

```
source ──Joern──▶ CPG ──▶ neutral JSON AST ──▶ Lean Core program ──▶ trust ledger
                   │                                   │
                   └─▶ formalization graph             └─▶ differential vs real runtime
```

For assembly and concrete kernel-checked assertions, start with:

```sh
python3.11 -m venv .venv   # machine dependencies require Python 3.10+
.venv/bin/python -m pip install -r requirements-machine.txt
./autoform.sh --machine examples/machine/add_aarch64.s Add \
  --assemble aarch64-unknown-linux-gnu --entry 0 \
  --register x0=3 --register x1=4 --stop 4 --expect x0=7
```

This proves the specified observation of the generated model. It does not prove
the compiler/lifter correct or infer a specification for all inputs.

> **Numbers in this file go stale.** A dozen artifacts describe the same metrics and they
> drift apart. Regenerate rather than trust:
> `./autoform.sh <src> <Name>` prints the ledger; `python3 scripts/sacm.py --module <Name>`
> prints the assurance case. `docs/` explains what each number means.

> Moved from the top-level README on 2026-12-15 so the README can stay a short introduction. Nothing was removed.
