---
title: Contributing and CI
group: project
order: 1
summary: How changes are checked, and the CI workflows that run on them.
---
## Workflows

This list is generated from `.github/workflows`.

{{gen workflows}}

## Tidy

{{fig 24}}

`scripts/tidy.py` formats `src/`, `tests/`, `scripts/` and `cartographer/` with `ruff format --line-length 100`. It
skips any file named in a `provenance/` record: those records store hashes of the scripts that produced each
artifact, and reformatting a script would change its hash. The `tidy` workflow runs it on request and opens a pull
request with the result.

{{file CONTRIBUTING.md}} lists the requirements for a change.
