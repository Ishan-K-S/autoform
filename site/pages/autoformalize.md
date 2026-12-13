---
title: Autoformalize
group: understand
order: 5
summary: An AI writes a Lean model per function, validated against real runs, then English properties, statements and proofs.
---
`autoform autoformalize SRC [Module]` goes from code to a validated Lean model, to English properties, to Lean
statements, to kernel proofs.

{{fig 10}}

## Stages

| stage | writes | what it does |
|---|---|---|
| model | `translation.json` | the AI writes one Lean definition per function; it is validated against real runs and against a second, independent translation. `--deep` uses the Joern translation instead |
| describe | `english.json` | English properties from docs, tests and the implementation (untrusted) |
| select | `selection.json` | with a judge: rank and budget the properties |
| formalize | `statements.json` | Lean statements over the translation's call template; each must elaborate |
| check | `checks.json` | bounded `decide +kernel` over a finite domain plus real CPython runs |
| adjudicate | `adjudication.json` | with a judge: classify counterexamples and repair statements |
| prove | `proofs.json` | a prover agent; every proof is re-checked by the kernel |
| emit | `emit.json` | surviving properties as pytest tests, run with the real interpreter |
| report | `report.json`, `report.md` | always written, even if a stage failed |

Each stage reads and writes JSON in one run directory. `run.json` records input hash, output hash, status, time and
spend, and a rerun skips any stage whose inputs and outputs are unchanged.

<div class="callout"><b>Budget is shared.</b> One <code>--budget-usd</code> cap covers every stage. If the model stage
spends it all, later stages report <code>ok</code> on empty input. Zero findings then means no result, not a clean
bill of health. Size the budget for the model stage first.</div>

## Trust levels

| level | meaning |
|---|---|
| **L1** | the model is proved, by the kernel, equal to the deep translation for the statement's argument shape |
| **L0** | the proof is about an AI-written model that agreed with the real code on every one of N tested inputs and with an independent second translation. Evidence of fidelity, not proof |
| deep | the statement is about the deep translation itself (`--deep`) |
| none | no validated model; results say nothing reliable about the code |

Only the kernel sets `PROVED`, `BOUNDED_HOLDS` or `REFUTED_MODEL`. The English and the Lean statements are untrusted.

## Backends and limits

{{fig 9}}

Backends are chosen with `AUTOFORM_CLAUDE_AUTH` (`login`, `api-key`, `api`, `bedrock`). Calls share an adaptive
concurrency gate and are retried with backoff on transient failures; credential errors are never retried.

| variable | effect |
|---|---|
| `AUTOFORM_LLM_CONCURRENCY` | maximum concurrent model calls (default 8; backs off on throttling) |
| `AUTOFORM_LLM_RETRIES`, `AUTOFORM_LLM_BACKOFF`, `AUTOFORM_LLM_BACKOFF_MAX` | retry count and backoff for transient failures |
| `AUTOFORM_AWS_PROFILE` | AWS profile for the `bedrock` backend (falls back to `AWS_PROFILE`); validated against the AWS config before any call |
| `AUTOFORM_LLM_ALLOWED_BACKENDS` | egress policy: which backends a run may use |

Methods are modelled only when a test directory (`--tests`) lets the tracer observe real receiver states.
Full detail: {{doc autoformalize.md autoformalize.md}}, {{doc harness.md harness.md}}.
