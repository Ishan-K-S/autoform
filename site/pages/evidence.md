---
title: Evidence and conformance
group: understand
order: 3
summary: How a function earns a level, from none to proved, and how the model is compared with the real runtime.
---
## Six levels

Every function receives exactly one level. The table shows what each level means and what it never means.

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

The differential oracle runs the repository's own test suite under a `sys.settrace` hook, records
`(function, receiver, args, outcome)` for every call that lands in a translated function, replays exactly those
tuples against the Lean interpreter, and compares structured values and exceptions. It covers a blind spot of every
other oracle: a proof about a semantics that does not match the runtime is a proof about the wrong `eval`.

Each comparison is one of **agree**, **diverge** or **inconclusive**. A divergence is a defect in the translation,
the semantics or the harness, never evidence about which side is right.

## The ledger

{{fig 6}}

{{fig 7}}

Detail: {{doc evidence-levels.md evidence-levels.md}}, {{doc ledger-schema.md ledger-schema.md}}, {{doc conformance-coverage.md conformance-coverage.md}}.
