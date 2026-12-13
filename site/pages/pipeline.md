---
title: The pipeline
group: understand
order: 1
summary: From source tree to evidence directory, stage by stage. Click a stage to see what it reads and writes.
---
## Stage explorer

Click a stage. Every artifact named here is written under `<workspace>/artifacts/pipeline/<Module>/`.

<div class="explorer"><ol>
<li><button>parse</button><template><h3>parse</h3><dl><dt>does</dt><dd>runs <code>joern-parse</code> to build a code property graph (CPG) of the source</dd><dt>writes</dt><dd><code>parse.log</code></dd><dt>note</dt><dd>if the dataflow overlays cannot run, it re-parses with <code>--nooverlays</code> and <code>cartographer/prepare_cpg.sc</code>; the dropped overlays are recorded in <code>pipeline.json</code></dd></dl></template></li>
<li><button>graph</button><template><h3>graph</h3><dl><dt>does</dt><dd>builds the call graph with effect classes and a formalizability score</dd><dt>script</dt><dd><code>cartographer/formalization_graph.sc</code></dd><dt>writes</dt><dd><code>formalization-graph.json</code>, <code>graph.log</code></dd></dl></template></li>
<li><button>export</button><template><h3>export</h3><dl><dt>does</dt><dd>exports the language-neutral JSON AST; a function the exporter cannot translate faithfully becomes a hole</dd><dt>script</dt><dd><code>cartographer/export_ast.sc</code></dd><dt>writes</dt><dd><code>ast-&lt;Module&gt;.json</code>, <code>frontend.json</code>, <code>export.log</code>, <code>provenance.log</code></dd><dt>fails if</dt><dd>the exporter produces an empty AST (0 functions)</dd></dl></template></li>
<li><button>render</button><template><h3>render</h3><dl><dt>does</dt><dd>turns the AST into a Lean <code>Autoform.Core.Program</code>, sharded into part modules when large</dd><dt>script</dt><dd><code>cartographer/render_lean.py</code></dd><dt>writes</dt><dd><code>Autoform/Generated/&lt;Module&gt;.lean</code>, <code>render.log</code></dd></dl></template></li>
<li><button>build</button><template><h3>build</h3><dl><dt>does</dt><dd><code>lake build</code> type-checks the generated model against the runtime</dd><dt>writes</dt><dd><code>build.log</code></dd></dl></template></li>
<li><button>runtime (conformance)</button><template><h3>runtime / conformance</h3><dl><dt>does</dt><dd>runs the repository's own tests under a trace hook, replays every recorded call against the Lean interpreter and compares values and exceptions</dd><dt>script</dt><dd><code>scripts/differential.py</code></dd><dt>writes</dt><dd><code>conformance.json</code>, <code>conformance.log</code></dd></dl></template></li>
<li><button>ledger</button><template><h3>ledger</h3><dl><dt>does</dt><dd>counts holes by label, the hole-free functions, the verifiable core and the call closure</dd><dt>source</dt><dd><code>scripts/ledger.lean.tmpl</code></dd><dt>writes</dt><dd><code>ledger-&lt;Module&gt;.json</code>, <code>ledger.log</code></dd></dl></template></li>
<li><button>assure (extra)</button><template><h3>assure</h3><dl><dt>does</dt><dd><code>assure</code> adds proved observation theorems, the coverage oracle, the mutation gate, the axiom audit with a fresh kernel replay, contracts, the assurance case and the guarantee</dd><dt>writes</dt><dd><code>specs.json</code>, <code>core-oracle.json</code>, <code>mutation.json</code>, <code>audit.json</code>, <code>sacm-&lt;Module&gt;.json</code>, <code>guarantee.json</code></dd></dl></template></li>
</ol><div class="detail"></div></div>

## The flow

{{fig 2}}

{{fig 3}}

## Front end: from source to AST

{{fig 16}}

The exporter and renderer are deliberately small. Two properties of the arrangement are load-bearing:

- **Nothing is silently dropped.** A construct the exporter cannot translate becomes an `Expr.hole` or `Stmt.hole`
  tagged with the CPG node label that produced it. The ledger counts holes by cause, and the assurance case turns
  each hole label into a named assumption, so an untranslated construct appears in the argument instead of
  vanishing from it.
- **Every number has an oracle that does not share the artefact's assumptions.** Static hole counting is computed
  from the same AST it describes. The execution and differential oracles exist to disagree with it.

## The workspace and its caches

{{fig 20}}

## What a run leaves behind

Built from `docs/cli.md`.

{{gen artifacts}}
