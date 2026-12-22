---
title: Quickstart
group: start
order: 2
summary: Install Autoform, check the install with the bundled demo, and run it on a repository.
---
<div class="callout"><b>Before you start.</b> You need macOS or Linux, Python 3.10 or later, and Git.
Autoform also uses Lean, Joern and a JDK; <code>autoform setup</code> installs any that are missing. To compare
code with its real runtime, that runtime must be installed too: CPython, <code>cc</code>, Java, Go, Node or Kotlin.</div>

## 1. Install

{{gen install}}

This installs support for source code. To work with compiled code as well (binaries and assembly, the
`machine` command), install the `machine` extra instead: `python -m pip install '.[machine]'`.

The command and the Python module are both named `autoform`. The toolchains, the build cache and the evidence
live in a **workspace** (`--workspace`, by default `.autoform-work`), so the installed files are never modified.

## 2. Check the install

```sh
autoform demo
```

`demo` translates a small C example that ships with the package and checks it with Lean. You should first see a
line starting `autoform demo: translating the bundled C example`. The first run also builds the Lean library, so
it takes a while; later runs are faster. The demo has passed when it exits with `0`: every stage ran, and the
model agreed with the real program.

## 3. Run it on a repository


```sh
autoform https://github.com/tkem/cachetools.git Cachetools --ref v7.1.7 --subdir src
```

Given a Git URL, Autoform runs the full assurance workflow. It clones the repository at `--ref`, takes an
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
