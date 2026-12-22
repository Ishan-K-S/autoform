---
title: Assurance: mutation, audit, guarantee
group: understand
order: 4
summary: The checks that test whether the proofs mean anything, and how the final claims are tied to artifact hashes.
---
`assure` runs everything `source` does, plus the checks described on this page, which look for evidence that proves nothing.

## Mutation testing

{{fig 11}}

`scripts/mutate.py` makes small changes (mutants) to the code a theorem is about, and checks the theorem again.
A theorem that still holds after every mutant does not constrain the code. Each theorem gets one verdict:

| verdict | meaning |
|---|---|
| `HAS TEETH` | every on-subject mutant was caught (score 1.0) |
| `WEAK` | some, not all, were caught |
| `VACUOUS` | none were caught: the theorem does not constrain the code |

Each surviving mutant is listed in `mutation.json`.

## Synthesised observation theorems

{{fig 12}}

## Audit

{{fig 13}}

The audit lists the axioms each proof uses, searches the source for `sorry` and `native_decide`, and replays the
proofs with `leanchecker --fresh`, a separate kernel run. The results are written to `audit.json`.

## Guarantee

{{fig 14}}

`guarantee.json` has `status: verified_scoped` only when every required check passed and the artifacts behind
each claim still match their recorded hashes. Otherwise the status is `unverified`, and the failed checks are listed.
It does not claim that the whole program is correct.

## Assurance case

{{fig 15}}

The assurance case is a structured argument in SACM, the Structured Assurance Case Metamodel. It has a top claim
(G1) and four goals under it: faithfulness (G2), coverage (G3), non-vacuity (G4) and proof validity (G5). Each leaf of
the argument cites an evidence file. Each hole label becomes a named `Assumption`, and a claim with no evidence is
kept and marked `UNDEVELOPED`.

| status | meaning |
|---|---|
| `SUPPORTED` | threshold met, no unaddressed defeater |
| `WEAK` | threshold met, but a defeater is unaddressed or the evidence is not attributable to this subject |
| `UNSUPPORTED` | checked, and the evidence does not reach the threshold |
| `DEFEATED` | checked, and the evidence *contradicts* the claim |
| `UNDEVELOPED` | not checked; no evidence is cited |

A claim is only as strong as the weakest of the goals under it. On a real corpus the top claim is often
`UNDEVELOPED`, and that is the expected result.
