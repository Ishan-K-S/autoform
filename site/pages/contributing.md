---
title: Contributing and CI
group: project
order: 1
summary: How changes are checked, and the workflows that run on them.
---
## Workflows

Built from `.github/workflows`.

{{gen workflows}}

## Tidy

{{fig 24}}

`scripts/tidy.py` formats `src/`, `tests/`, `scripts/` and `cartographer/` with `ruff format --line-length 100`. It skips any
file named in a `provenance/` record, because those records bind digests of the scripts that produced artifacts and
a reformat would invalidate them. The `tidy` workflow runs it on demand and opens its own pull request.

See {{file CONTRIBUTING.md}} for the rules a change must meet.
