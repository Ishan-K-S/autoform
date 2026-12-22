---
title: Evidence and conformance
group: understand
order: 3
summary: The evidence levels a function can reach, from none to proved, and how the model is compared with the real runtime.
---
## Six levels

Each function is assigned one level. The table gives what each level means, and what it does not mean.

{{fig 5}}

| level | what it means | what it does *not* mean |
|---|---|---|
| `none` | the frontend exported no function by this name | that the function is wrong |
| `hole` | the translation contains at least one named hole | anything about its behaviour |
| `translated` | hole-free, rendered to Lean and type-checked | that the model matches the runtime |
| `oracle-agreed` | every recorded runtime case agreed with the model | anything about unrecorded inputs |
| `proved` | a theorem that the model reproduces the recorded cases is proved in the kernel, with no `sorry`, `native_decide` or new axiom | that the function is correct for all inputs |
| `refuted` | the model and runtime **disagree** on a recorded input, or a candidate theorem has a counterexample | which side is right |

## Conformance: model against the real runtime

{{fig 4}}

The differential oracle runs the repository's own test suite with a `sys.settrace` hook. For each call into a
translated function it records `(function, receiver, args, outcome)`. It then replays those calls on the Lean
interpreter and compares the values and exceptions. No other oracle covers this: if the semantics do not match the
runtime, a proof about them is a proof about a different program.

Each comparison is **agree**, **diverge** or **inconclusive**. A divergence means there is a defect in the
translation, the semantics or the test harness. It does not show which side is right.

## The ledger

{{fig 6}}

{{fig 7}}

Detail: {{doc evidence-levels.md evidence-levels.md}}, {{doc ledger-schema.md ledger-schema.md}}, {{doc conformance-coverage.md conformance-coverage.md}}.
