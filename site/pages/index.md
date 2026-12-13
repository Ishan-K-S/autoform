---
title: autoform
group: start
order: 1
summary: Check a faithful Lean 4 model of your code against the real runtime, with every gap named.
---
<div class="hero" markdown="1">

**Autoform builds a mathematical model of your code and checks it against the real thing.**
Point it at a repository. It translates the source into a {{term Lean}} model, runs your own tests on both the real
runtime and the model, compares the results, proves what it observed, then attacks its own proofs to see whether they
mean anything. It writes an evidence folder where every claim is tied to files you can inspect.

Where it cannot model something faithfully, it says so with a named gap (a {{term hole}}). It never guesses.

<div class="cta" markdown="0"><a class="btn primary" href="quickstart.html">Run it on a repository</a><a class="btn" href="pipeline.html">See how it works</a><a class="btn" href="results.html">See the results</a><a class="btn" href="trust.html">Can I trust it?</a></div>
</div>

<div class="callout warn"><b>Alpha.</b> Autoform does not warrant the correctness of arbitrary software, and its reports
say so. Read an exit code of <code>1</code> as "finished, with named gaps", which is the usual outcome on a real repository.</div>

## What goes in, what comes out

<div class="io">
<div><h4>You give it</h4>A source directory or Git URL, a module name, and optionally a ref.
<pre><code>autoform https://github.com/tkem/cachetools.git Cachetools \
  --ref v7.1.7 --subdir src</code></pre></div>
<div class="arr">→</div>
<div><h4>You get</h4>An evidence folder, for example:<br>
<code>conformance.json</code> model vs real runtime<br>
<code>ledger-*.json</code> holes, by cause<br>
<code>mutation.json</code> do the proofs mean anything<br>
<code>audit.json</code> axioms, fresh kernel replay<br>
<code>guarantee.json</code> the claims established, hash-bound</div>
</div>

## Start with what you want to do

<div class="three">
<div><b>Try it</b><p>Install, check your toolchain with <code>autoform doctor</code>, run one command. <a href="quickstart.html">Quickstart →</a></p></div>
<div><b>Judge whether to trust it</b><p>What it measured on four real libraries, what it found, and what it has not shown. <a href="results.html">Results →</a> · <a href="trust.html">Trust model →</a></p></div>
<div><b>Understand or contribute</b><p>The pipeline stage by stage, the Core language, and a filterable map of every source file. <a href="pipeline.html">Pipeline →</a> · <a href="modules.html">Source map →</a></p></div>
</div>

## How to read this site

The sidebar's **Learn, in order** section is numbered. Each page stands alone, but they build on each other:

<ol class="steps">
<li><b><a href="pipeline.html">The pipeline</a></b> — what happens between “source code” and “evidence folder”.</li>
<li><b><a href="core-language.html">The Core language</a></b> — the small interpreter everything is translated into.</li>
<li><b><a href="evidence.html">Evidence and conformance</a></b> — how a function earns a level, from <code>none</code> to <code>proved</code>.</li>
<li><b><a href="assurance.html">Assurance</a></b> — the gates that try to show the evidence is hollow.</li>
<li><b><a href="autoformalize.html">Autoformalize</a></b> — the AI-assisted path: model, English properties, proofs.</li>
<li><b><a href="change-review.html">Regress, PR and machine code</a></b> — compare two commits, review a change, lift binaries.</li>
</ol>

Unfamiliar word? Terms with a dotted underline show their meaning on hover, and every one is in the <a href="glossary.html">glossary</a>.
Press <kbd>/</kbd> anywhere to search.

## The whole thing in one picture

{{fig 2}}

Read it left to right. The top row builds the model; the bottom row never trusts it, and replays the project's own tests
against it. Click the figure to enlarge it.

## At a glance

{{gen stats}}

| layer | language | role |
|---|---|---|
| Core semantics | Lean 4 | the interpreter every model runs on and every theorem is about |
| Exporter and renderer | Joern script, Python | source → neutral JSON AST → generated Lean |
| Oracles and gates | Python | differential testing, mutation, audit, guarantee, assurance case |
| `autoform` package | Python | the command line, `autoformalize` and `formalize` |

Exact sizes of each trusted component are on the <a href="trust.html#how-big-is-the-trusted-base">trust page</a>.
