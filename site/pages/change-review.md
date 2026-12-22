---
title: Regress, PR and machine code
group: understand
order: 6
summary: Compare two commits by what each can prove, review a change per function, and lift compiled code.
---
## `regress`: compare two commits

{{fig 18}}

`autoform regress SRC --base REF [--head REF]` runs the pipeline at two commits and compares what could be proved
at each. It exits with `1` if anything that held at the base commit no longer holds, or if the two diverge.

## `pr`: review a pull request

`autoform pr SRC Module --base REF` reports on each function the change touched: its evidence level and the reason,
its artifacts, holes, oracle counts, theorems and mutation verdicts. The report is written as SARIF and as Markdown.
The command exits with `1` when a function is refuted, or, with `--fail-on behaviour-changed`, when a changed
function behaves differently. It exits with `3` when, with `--fail-on behaviour-changed` or `no-evidence`, the
behaviour of no changed non-test function could be compared.

## `machine`: binaries and assembly

{{fig 19}}

`autoform machine INPUT [Module]` translates a binary or assembly file into SLEIGH p-code, builds a Lean model of
it, and checks concrete assertions against the model. `regress --machine --files F…` compares compiled code at two
commits in the same way, with the results checked by the kernel on the p-code. See
{{doc machine-code.md machine-code.md}}.
