---
title: Autoformalize
group: understand
order: 5
summary: An AI writes a Lean model per function, validated against real runs, then English properties, statements and proofs.
---
`autoform autoformalize SRC [Module]` uses an AI model to write a Lean model of the code and checks it against real
runs. It then writes English properties of the code, turns them into Lean statements, and tries to prove them in
the kernel.

{{fig 10}}

## Stages

| stage | writes | what it does |
|---|---|---|
| model | `translation.json` | the AI writes one Lean definition per function, which is checked against real runs and against a second, independent translation. `--deep` uses the Joern translation instead |
| describe | `english.json` | English properties from docs, tests and the implementation (untrusted) |
| select | `selection.json` | a judge model ranks the properties and decides which fit the budget |
| formalize | `statements.json` | Lean statements over the translation's call template; each must elaborate |
| check | `checks.json` | bounded `decide +kernel` over a finite domain plus real CPython runs |
| adjudicate | `adjudication.json` | a judge model classifies counterexamples and repairs statements |
| prove | `proofs.json` | a prover agent; every proof is re-checked by the kernel |
| emit | `emit.json` | the remaining properties are written as pytest tests and run with the real interpreter |
| report | `report.json`, `report.md` | always written, even if a stage failed |

Each stage reads and writes JSON files in one run directory. `run.json` records each stage's input hash, output
hash, status, time and cost, and a rerun skips any stage whose inputs and outputs have not changed.

<div class="callout"><b>The budget is shared.</b> One <code>--budget-usd</code> limit covers every stage. If the model
stage spends all of it, the later stages report <code>ok</code> on empty input, and a report with no findings then
means nothing was checked. Set the budget with the model stage's cost in mind.</div>

## Trust levels

| level | meaning |
|---|---|
| **L1** | the model is proved, by the kernel, equal to the deep translation for the statement's argument shape |
| **L0** | the proof is about an AI-written model that agreed with the real code on all N tested inputs, and with an independent second translation. This is evidence that the model is faithful, but not a proof |
| deep | the statement is about the deep translation itself (`--deep`) |
| none | there is no validated model, so the results say nothing reliable about the code |

Only the kernel can set `PROVED`, `BOUNDED_HOLDS` or `REFUTED_MODEL`. The English properties and the Lean statements are not trusted.

## Backends and limits

{{fig 9}}

`AUTOFORM_CLAUDE_AUTH` selects the backend: `login`, `api-key`, `api` or `bedrock`. All calls share one concurrency
limit, which adjusts to throttling. Transient failures are retried with backoff; credential errors are not retried.

| variable | effect |
|---|---|
| `AUTOFORM_LLM_CONCURRENCY` | maximum concurrent model calls (default 8; backs off on throttling) |
| `AUTOFORM_LLM_RETRIES`, `AUTOFORM_LLM_BACKOFF`, `AUTOFORM_LLM_BACKOFF_MAX` | retry count and backoff for transient failures |
| `AUTOFORM_AWS_PROFILE` | AWS profile for the `bedrock` backend (falls back to `AWS_PROFILE`); validated against the AWS config before any call |
| `AUTOFORM_LLM_ALLOWED_BACKENDS` | egress policy: which backends a run may use |

Methods are modelled only when a test directory (`--tests`) is given, so the tracer can record real receiver
states. Details are in {{doc autoformalize.md autoformalize.md}} and {{doc harness.md harness.md}}.
