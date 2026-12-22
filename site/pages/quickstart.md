---
title: Quickstart
group: start
order: 2
summary: Install Autoform, check the toolchain, and run it on a repository.
---
## Install

Autoform needs Python 3.10 or later on macOS or Linux. It also needs Git, Lean (installed with `elan`), Joern, and
the runtime of each source language to be compared: CPython, `cc`, Java, Go, Node or Kotlin. `autoform doctor`
lists any that are missing and how to install them.

{{gen install}}

The package is published as `autoform-lean`, and both the command and the Python module are named `autoform`.
Pip installs the package with a bundled runtime. The toolchains run in a **workspace** (`--workspace`, by default
`.autoform-work`), which holds the build cache and the evidence, so the installed files are never modified.

## Run it

```sh
autoform https://github.com/tkem/cachetools.git Cachetools --ref v7.1.7 --subdir src
```

Given only a Git URL, Autoform runs the full assurance workflow. It clones the repository at `--ref`, takes an
inventory of its files, and translates every supported language. It then compares the model with the real runtime
on the repository's own tests and proves theorems about the results. Finally it runs the mutation gate, audits the
axioms, replays the proofs in a fresh kernel, and writes `guarantee.json`.

### What the exit code means

| exit | meaning |
|---|---|
| `0` | every check the command requires passed |
| `1` | the workflow finished, but left named holes, found a regression or divergence, or (for `pr`) refuted a function. This is the usual result on a real repository; read `run.json` and `guarantee.json` together |
| `2` | the run could not start or complete: for example a bad module name, missing Joern, a workspace in use, or a dirty tree |
| `3` | `pr --fail-on …` was inconclusive: the behaviour of no changed non-test function could be compared |
| `128+N` | interrupted by signal N (`--timeout` expiry is `143`) |

## The commands

{{gen subcommands}}

{{fig 1}}

`SRC` is a directory or a Git URL. A URL is cloned to a detached checkout at `--ref`, and the report records the
exact commit. The checkout is deleted when the run ends, unless `--keep-checkout` is given.
