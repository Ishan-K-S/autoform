---
title: Trust model
group: trust
order: 1
summary: What the four oracles each catch, what the trusted base is made of, and what is never claimed.
---
> **A check that shares an assumption with the thing it checks will flatter it.**

This is the observed failure mode of the project, four separate times: a coverage metric computed by folding over an
AST cannot see what the interpreter does with that AST; a vacuity check cannot see whether a theorem constrains what it
mentions; a translated specification cannot see that the translation destroyed its content; an oracle reading a stale
cache shares the previous artefact's assumptions. The defence is an oracle that does not share them.

{{fig 8}}

## The four oracles

They are not redundant. Each sees a class of failure the others are structurally blind to.

| oracle | catches | script | independent of |
|---|---|---|---|
| differential testing | semantics that disagree with reality | `scripts/differential.py` | the translation: it is the real runtime |
| mutation | specifications that constrain nothing | `scripts/mutate.py` | the theorem: it attacks the subject |
| execution coverage | coverage claims the interpreter never exercises | `scripts/core_oracle.py` | static hole counting |
| kernel replay | proofs that only hold inside the build's own state | `scripts/audit_all.py` | the build: a fresh `leanchecker` pass |

## How big is the trusted base?

{{gen tcb}}

## Guard rails

{{fig 21}}

## Sandbox

Every process that runs the code under test goes through one sandbox in `scripts/sandbox.py`.

| host | mechanism | confines |
|---|---|---|
| macOS | `sandbox-exec` with a generated seatbelt profile | network denied, writes limited to the work directory |
| Linux | `bwrap` when it runs | read-only host tree, writable work directory, empty network namespace |
| Linux fallback | `unshare -rn` | network only; the record says writes are *not* limited. `AUTOFORM_SANDBOX=strict` refuses it |
| none | the launch **fails** | opt out with `AUTOFORM_SANDBOX=off`, recorded in every artifact |

{{fig 22}}

## Cross-checks

{{fig 23}}

The assurance case and `guarantee.json` are checked against each other, so neither can quietly claim more than the other.

## What is never established

Autoform does not establish whole-program correctness, correctness on unrecorded inputs, or anything about code
outside the translated subset. The full list is in {{doc trust-model.md trust-model.md}} section 5.
