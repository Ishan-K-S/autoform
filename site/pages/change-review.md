---
title: Regress, PR and machine code
group: understand
order: 6
summary: Compare two commits by what each can prove, review a change per function, and lift compiled code.
---
## `regress`: nothing that held at base is lost

{{fig 18}}

`autoform regress SRC --base REF [--head REF]` runs the pipeline at two commits and compares them by what each could
prove. Exit `1` on a regression or divergence.

## `pr`: evidence level of every function a change touched

`autoform pr SRC Module --base REF` reports, for each changed function, its evidence level, reason, artifacts, holes,
oracle counts, theorems and mutation verdicts, as SARIF and Markdown. Exit `1` when a function is refuted, or, with
`--fail-on behaviour-changed`, when a changed function's behaviour changed. Exit `3` means the gate compared nothing:
with `--fail-on behaviour-changed` or `no-evidence`, not one changed non-test function was behaviour-compared.

## `machine`: binary and assembly

{{fig 19}}

`autoform machine INPUT [Module]` lifts binary or assembly to SLEIGH p-code, builds a Lean model of it and checks
concrete assertions. `regress --machine --files F…` runs the same comparison on compiled code, kernel-checked on lifted
p-code. See {{doc machine-code.md machine-code.md}}.
