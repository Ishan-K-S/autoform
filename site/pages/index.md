---
title: autoform
group: start
order: 1
summary: Executable Lean 4 models of real code, checked against the real runtime, with every gap named.
---
Autoform does not formalize *programs*; it formalizes the *language*. A program becomes data
(`Autoform.Core.Program`) and every property is a theorem about `eval` applied to that data. A construct the
translation cannot model faithfully becomes a **named hole**, never a guess, and the hole counts are the
coverage metric. There is no `sorry`, no `native_decide` and no added axiom in the trusted path; a gate checks
that on every build.

{{gen stats}}

<div class="callout warn"><b>Alpha.</b> The package does not warrant the correctness of arbitrary software, and
its reports say so. It is not on PyPI yet: install from a checkout (see <a href="quickstart.html">Quickstart</a>).</div>

## Pick your path

<div class="paths">
<a class="path" href="quickstart.html"><b>Run it</b><span>Install, check your toolchain, run the whole workflow on a repository in one command.</span></a>
<a class="path" href="pipeline.html"><b>Understand the pipeline</b><span>Each stage, what it reads, what it writes, and what the stage explorer shows.</span></a>
<a class="path" href="trust.html"><b>Decide what to trust</b><span>The four oracles, the five statuses, the trusted base, and what is never claimed.</span></a>
<a class="path" href="autoformalize.html"><b>Autoformalize</b><span>AI-written Lean models, validated against real runs, then English properties and proofs.</span></a>
<a class="path" href="cli.html"><b>Look something up</b><span>Commands, environment variables, artifacts, exit codes.</span></a>
<a class="path" href="modules.html"><b>Read the code</b><span>Every source file, its size and what it says it is. Filterable.</span></a>
</div>

## The whole thing in one picture

{{fig 2}}

Read it left to right: a source tree is parsed into a code property graph, exported as a language-neutral AST,
rendered as Lean, built, and then four independent checks look at the result. The next pages take each box in turn.

## What the project is made of

| layer | language | role |
|---|---|---|
| Core semantics | Lean 4 | the interpreter every model runs on and every theorem is about |
| Exporter and renderer | Joern script, Python | source → neutral JSON AST → generated Lean |
| Oracles and gates | Python | differential testing, mutation, audit, guarantee, assurance case |
| `autoform` package | Python | the command line, `autoformalize` and `formalize` |

Exact sizes of each trusted component are on the <a href="trust.html#how-big-is-the-trusted-base">trust page</a>.
