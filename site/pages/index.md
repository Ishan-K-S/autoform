---
title: autoform
group: start
order: 1
summary: Lean 4 models of real code, checked against the project's own tests on the real runtime.
---
<div class="hero" markdown="1">

Autoform is an open-source tool that translates a repository's source code into a {{term Lean}} model and checks
that model against the real program. It runs the project's own tests on the real runtime, replays the same calls on
the model, and compares the results. It then proves theorems about what it observed and runs checks designed to
find theorems that say nothing. The output is an evidence folder, and each claim in it points to the files that
support it.

Code that Autoform cannot translate exactly is marked with a named {{term hole}} instead of an approximation.

<div class="cta" markdown="0"><a class="btn primary" href="quickstart.html">Run it on a repository</a><a class="btn" href="pipeline.html">See how it works</a><a class="btn" href="results.html">See the results</a><a class="btn" href="trust.html">Trust model</a></div>
</div>

<div class="callout warn"><b>Alpha.</b> Autoform does not show that a program is correct, and its reports do not
claim to. On a real repository the usual exit code is <code>1</code>: the run finished, and some code was left as
named holes.</div>

## Input and output

<div class="io">
<div><h4>Input</h4>A source directory or Git URL, a module name, and optionally a Git ref.
<pre><code>autoform https://github.com/tkem/cachetools.git Cachetools \
  --ref v7.1.7 --subdir src</code></pre></div>
<div class="arr">→</div>
<div><h4>Output</h4>An evidence folder, including:<br>
<code>conformance.json</code> results of the model against the real runtime<br>
<code>ledger-*.json</code> holes, counted by cause<br>
<code>mutation.json</code> whether each theorem detects broken code<br>
<code>audit.json</code> axioms used, and a fresh kernel replay<br>
<code>guarantee.json</code> the claims the run established, with artifact hashes</div>
</div>

## Where to start

<div class="three">
<div><b>Run it</b><p>Install it, check the toolchain with <code>autoform doctor</code>, and run one command. <a href="quickstart.html">Quickstart →</a></p></div>
<div><b>Evaluate it</b><p>Measurements on four Python libraries, the bugs the checks found, and the limits of the results. <a href="results.html">Results →</a> · <a href="trust.html">Trust model →</a></p></div>
<div><b>Contribute</b><p>The pipeline stage by stage, the Core language, and a searchable list of every source file. <a href="pipeline.html">Pipeline →</a> · <a href="modules.html">Source map →</a></p></div>
</div>

## Reading order

The pages under **Learn, in order** in the sidebar can be read on their own, but each assumes the ones before it:

<ol class="steps">
<li><b><a href="pipeline.html">The pipeline</a></b>: the stages between the source code and the evidence folder.</li>
<li><b><a href="core-language.html">The Core language</a></b>: the small interpreter that all code is translated into.</li>
<li><b><a href="evidence.html">Evidence and conformance</a></b>: the evidence levels a function can reach, from <code>none</code> to <code>proved</code>.</li>
<li><b><a href="assurance.html">Assurance</a></b>: the checks that look for proofs and claims with no real content.</li>
<li><b><a href="autoformalize.html">Autoformalize</a></b>: the AI-assisted workflow, from a model to English properties to proofs.</li>
<li><b><a href="change-review.html">Regress, PR and machine code</a></b>: comparing two commits, reviewing a pull request, and working with compiled code.</li>
</ol>

Terms with a dotted underline show a definition on hover, and all of them are listed in the <a href="glossary.html">glossary</a>.
Press <kbd>/</kbd> on any page to search.

## Overview

{{fig 2}}

The top row builds the model. The bottom row checks it: the project's own tests run on the real runtime, and each
recorded call is replayed on the model. Click the figure to enlarge it.

## Components

{{gen stats}}

| layer | language | role |
|---|---|---|
| Core semantics | Lean 4 | the interpreter that every model runs on, and that every theorem is about |
| Exporter and renderer | Joern script, Python | source → neutral JSON AST → generated Lean |
| Oracles and gates | Python | differential testing, mutation testing, audit, guarantee, assurance case |
| `autoform` package | Python | the command line, `autoformalize` and `formalize` |

The size of each trusted component is listed on the <a href="trust.html#how-big-is-the-trusted-base">trust page</a>.
