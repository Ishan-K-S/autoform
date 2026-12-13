---
title: Assurance: mutation, audit, guarantee
group: understand
order: 4
summary: The gates that attack the proofs, and how the final claims are bound to artifact hashes.
---
`assure` is `source` plus everything that tries to show the evidence is hollow.

## Specifications with teeth: mutation

{{fig 11}}

`scripts/mutate.py` applies mutants to the subject and re-checks each theorem. A theorem that still holds after
every mutant constrains nothing. Each theorem receives a verdict:

| verdict | meaning |
|---|---|
| `HAS TEETH` | every on-subject mutant was caught (score 1.0) |
| `WEAK` | some, not all, were caught |
| `VACUOUS` | none were caught: the theorem does not constrain the subject |

Every survivor is listed in `mutation.json`.

## Synthesised observation theorems

{{fig 12}}

## Audit

{{fig 13}}

The audit sweeps for axioms, scans for escapes (`sorry`, `native_decide`) and replays the proofs with
`leanchecker --fresh`, an independent kernel pass. The result is `audit.json`.

## Guarantee

{{fig 14}}

`guarantee.json` has `status: verified_scoped` only when every required check passed and every listed claim's
artifacts hash as recorded. Otherwise it is `unverified`, with the failed checks named. It never claims
whole-program correctness.

## Assurance case

{{fig 15}}

The assurance case is a structured argument (SACM): top claim G1, faithfulness G2, coverage G3, non-vacuity G4 and
proof validity G5. Each leaf cites an evidence file. Every hole label becomes a named `Assumption`, and a claim
with no evidence is emitted as `UNDEVELOPED` rather than dropped.

| status | meaning |
|---|---|
| `SUPPORTED` | threshold met, no unaddressed defeater |
| `WEAK` | threshold met, but a defeater is unaddressed or the evidence is not attributable to this subject |
| `UNSUPPORTED` | **we checked** and the evidence does not reach the threshold |
| `DEFEATED` | we checked and the evidence *contradicts* the claim |
| `UNDEVELOPED` | **we never checked**; no evidence is cited |

Combination is conjunctive: an argument is as strong as its weakest leg. A top claim that is `UNDEVELOPED` on a real
corpus is the correct answer, not a bug.
