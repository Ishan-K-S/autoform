---
title: Quickstart
group: start
order: 2
summary: Install from a checkout, check your toolchain, and run the full workflow.
---
## Install

Python 3.10+ on macOS or Linux. External prerequisites: Git, Lean via `elan`, Joern, and the runtime of each
source language you want compared (CPython, `cc`, Java, Go, Node, Kotlin). `autoform doctor` names every missing one
and how to install it.

```sh
git clone https://github.com/mbhatt1/autoform && cd autoform
python -m pip install '.[machine]'      # omit [machine] for source code only
autoform doctor
```

The distribution is `autoform-lean`; the command and import name are `autoform`. Pip installs the package with a
bundled runtime; the heavy toolchains run in a **workspace** (`--workspace`, default `.autoform-work`) that holds
the build cache and evidence, so installed files stay read-only.

## Run it

```sh
autoform https://github.com/tkem/cachetools.git Cachetools --ref v7.1.7 --subdir src
```

A Git URL alone is the full assurance workflow: clone at `--ref`, inventory the repository, translate every
supported language, compare the model with the real runtime on the repository's own tests, prove the
observations, run the mutation gate, audit the axioms, replay the proofs in a fresh kernel, and write
`guarantee.json`.

### What the exit code means

| exit | meaning |
|---|---|
| `0` | success for the command's own claim: every required check passed |
| `1` | the workflow finished with named gaps, a regression or divergence, or `pr` refuted a function. The usual outcome on a real repository: read `run.json` and `guarantee.json` together |
| `2` | invocation, setup or orchestration failure: bad module name, missing Joern, busy workspace, refused dirty tree |
| `3` | `pr --fail-on …` was inconclusive: no changed non-test function was behaviour-compared |
| `128+N` | interrupted by signal N (`--timeout` expiry is `143`) |

## The commands

{{gen subcommands}}

{{fig 1}}

`SRC` is a directory or a Git URL. A URL is cloned to a detached checkout at `--ref`, the exact commit is recorded
in the report, and the checkout is deleted when the run ends unless `--keep-checkout` is given.
