---
title: Trust model
group: trust
order: 1
summary: What each of the four oracles catches, what the trusted base contains, and what Autoform does not claim.
---
A check that relies on the same assumptions as the thing it checks tends to agree with it, even when both are wrong.
This has happened in the project four times:

- A coverage count computed from the AST could not show what the interpreter actually does with that AST.
- A vacuity check could not show whether a theorem constrains the code it mentions.
- A translated specification could not show that the translation had lost its meaning.
- An oracle that read a stale cache inherited the assumptions of the older artifact.

So each claim is checked by an oracle that does not rely on those assumptions.

{{fig 8}}

## The four oracles

Each oracle catches a kind of failure that the other three cannot detect.

| oracle | catches | script | independent of |
|---|---|---|---|
| differential testing | semantics that disagree with reality | `scripts/differential.py` | the translation: it is the real runtime |
| mutation | specifications that constrain nothing | `scripts/mutate.py` | the theorem: it changes the code the theorem is about |
| execution coverage | coverage claims the interpreter never exercises | `scripts/core_oracle.py` | static hole counting |
| kernel replay | proofs that only hold inside the build's own state | `scripts/audit_all.py` | the build: a fresh `leanchecker` pass |

## How big is the trusted base?

{{gen tcb}}

## Guard rails

{{fig 21}}

## Sandbox

Every process that runs the code under test is started through the sandbox in `scripts/sandbox.py`.

| host | mechanism | confines |
|---|---|---|
| macOS | `sandbox-exec` with a generated seatbelt profile | network denied, writes limited to the work directory |
| Linux | `bwrap` when it runs | read-only host tree, writable work directory, empty network namespace |
| Linux fallback | `unshare -rn` | network only, and the record states that writes are *not* limited. `AUTOFORM_SANDBOX=strict` refuses this mode |
| none | the launch **fails** | `AUTOFORM_SANDBOX=off` turns the sandbox off, and every artifact records that it was off |

{{fig 22}}

## Cross-checks

{{fig 23}}

The assurance case and `guarantee.json` are checked against each other, so one cannot claim more than the other without the check failing.

## What Autoform does not establish

Autoform does not show that a whole program is correct, that it is correct on inputs no test recorded, or anything
about code it could not translate. The full list is in section 5 of {{doc trust-model.md trust-model.md}}.
