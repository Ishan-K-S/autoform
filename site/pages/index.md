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

**Languages:** Python, C and C++, Java and Kotlin, Go, JavaScript and TypeScript, and machine code (ELF, PE and
Mach-O binaries, and assembly). Python is the reference language, and the published measurements so far are all on
Python libraries. Coverage for each language is in {{doc languages.md languages.md}}.

**What a run needs:** Lean, Joern and a JDK, which `autoform setup` installs, plus the runtime of each language
you want compared. The first run also builds the Lean library, which takes a while. Only `autoformalize` and
`formalize` use an AI model; they need access to Claude (a login, an API key, or AWS Bedrock).

<div class="cta" markdown="0"><a class="btn primary" href="quickstart.html">Run it on a repository</a></div>
<p class="ctalinks" markdown="0">Or <a href="pipeline.html">see how it works</a> · <a href="results.html">see the results</a> · <a href="trust.html">read the trust model</a></p>
<p class="tip" markdown="0">Terms with a dotted underline show a definition when you hover over them; all of them are in the <a href="glossary.html">glossary</a>. Press <kbd>/</kbd> on any page to search.</p>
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
<div><b>Contribute</b><p>How to set up a checkout, run the checks, and what a pull request needs. <a href="contributing.html">Contributing →</a> · <a href="pipeline.html">Pipeline →</a></p></div>
</div>

The numbered pages under **Learn, in order** in the sidebar explain how it works, one step at a time.

## Overview

{{fig 2}}

## Components

{{gen stats}}

| layer | language | role |
|---|---|---|
| Core semantics | Lean 4 | the interpreter that every model runs on, and that every theorem is about |
| Exporter and renderer | Joern script, Python | source → neutral JSON AST → generated Lean |
| Oracles and gates | Python | differential testing, mutation testing, audit, guarantee, assurance case |
| `autoform` package | Python | the command line, `autoformalize` and `formalize` |

The size of each trusted component is listed on the <a href="trust.html#how-big-is-the-trusted-base">trust page</a>.
