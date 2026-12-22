---
title: Contributing and CI
group: project
order: 1
summary: How to set up a checkout, check a change, and open a pull request.
---
## Set up a checkout

On a fresh clone, {{file scripts/bootstrap.sh}} installs the pinned toolchains, then runs the build, the
conformance oracle and the audit in one go. Section 1 of {{doc running.md running.md}} describes each step.

## Check a change

These three must pass before a pull request:

```sh
lake build                                 # must finish with no errors
python3 scripts/audit_all.py --strict      # axioms, escape hatches, kernel replay
lake env lean Demo.lean 2>&1 | grep -E "TRUSTED-CODE LEAK|VACUOUS"   # both must appear
```

The Python tests run the same way as in CI:

```sh
python3 -m pip install pytest -r requirements.txt
python3 -m pytest tests/ -q
```

If you changed the exporter, the renderer or the semantics, also run the whole pipeline on at least one corpus
and compare its ledger with the previous one:

```sh
./assure.sh <src-dir> <ModuleName>
```

A number that moves is a result. Report which way it moved and why, instead of regenerating the artifacts
without comment.

## What a pull request needs

- **Explain why, not only what.** The commit history is part of the project's evidence.
- **Name the check behind any moved number.** A change that moves a figure says which oracle confirmed it.
- **Use a hole, not a guess.** Code that cannot be translated exactly becomes a labelled hole.
- **No `sorry`.** Record an open obligation instead.
- **No escape hatches in the Core:** no `partial`, `unsafe`, `native_decide`, `@[implemented_by]` or `@[extern]`.
- **Never edit `Autoform/Generated/` by hand.** Fix the exporter or the renderer instead.

A problem that cannot be fixed yet is still worth landing, as a labelled hole, an open obligation, or a note in
the design record. {{file CONTRIBUTING.md}} gives the full rules and the reasons for each.

## Questions and bug reports

Bug reports, feature requests and questions go in the
<a href="https://github.com/mbhatt1/autoform/issues">issue tracker</a>. For a bug, include the Autoform version, the
operating system, the toolchain versions, the exact command, the source revision and a small example that shows
the problem. For security problems, follow {{file SECURITY.md}}: use private reporting, and keep exploit details out of
public issues.

## CI workflows

This list is generated from `.github/workflows`.

{{gen workflows}}

## Tidy

{{fig 24}}

`scripts/tidy.py` formats `src/`, `tests/`, `scripts/` and `cartographer/` with `ruff format --line-length 100`. It
skips any file named in a `provenance/` record: those records store hashes of the scripts that produced each
artifact, and reformatting a script would change its hash. The `tidy` workflow runs it on request and opens a pull
request with the result.

{{file CONTRIBUTING.md}} lists the requirements for a change.
