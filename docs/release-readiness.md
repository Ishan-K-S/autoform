# Release readiness (local gates)

Scope: the gates of [releasing.md](releasing.md) sections 2 to 5 that can run on one
developer machine without Lean artifacts, CI or publishing. Nothing was uploaded, tagged
or pushed. Build products were written outside the tree (a scratch directory). Hashes,
file counts and timings below belong to the run on commit `ad6e4a4df1` and are not
reproducible claims about later commits; re-run the commands.

| Gate | Command | Result | Notes |
|---|---|---|---|
| Version equality | `scripts/release_check.sh` check 2 | PASSED for three sources, FAILED for the fourth | `pyproject.toml`, `src/autoform/__init__.py`, `lakefile.toml` all `0.0.1`. The first CHANGELOG heading is `[Unreleased]`, so `release_check.sh` reports FAIL; that is the expected state before the cut (releasing.md section 5, step 2). |
| `release_check.sh` (whole) | `scripts/release_check.sh` | FAILED, exit 1 (NOT READY) | Clean tree: ok. Also FAIL: CHANGELOG heading; tag `v0.0.1` already exists locally and on origin (`git tag -l`, `git ls-remote --tags origin`); `ci.yml` and `source.yml` have no completed run on this HEAD. `package.yml` and `machine.yml` succeeded on HEAD. `autoform-lean 0.0.1` is not on PyPI (404). The existing tag is a real blocker for a `0.0.1` cut: decide whether to move to a new version or handle the tag deliberately; this was not touched. |
| `python -m build` | `python -m build --outdir <scratch>` | PASSED | sdist `autoform_lean-0.0.1.tar.gz` and wheel `autoform_lean-0.0.1-py3-none-any.whl`. Tree stayed clean afterwards (`git status --porcelain` empty). |
| `twine check --strict` | on both files | PASSED | |
| `scripts/check_distribution.py` | on the output dir | PASSED | status passed, version 0.0.1, 222 runtime files. |
| Wheel payload | `unzip -l` | PASSED | Wheel holds `autoform/runtime.zip` (222 entries: `Autoform/`, `cartographer/`, `scripts/`, `docs/`, `examples/`, pins and `autoform.sh`). No `artifacts/` directory, `__pycache__`, `.pyc` or `.lake` in the wheel or in `runtime.zip`. The sdist contains no `artifacts/`, `__pycache__`, `.pyc` or `.lake` paths either (it ships `tests/` and `docs/` by `MANIFEST.in`; `cache` matches are only source names such as `oracle_cache.py`). |
| Fresh venv install | `uv venv`; install `autoform-lean[machine] @ file://<wheel>` | PASSED | The `machine` extra resolved (hypothesis, pypcode, pyelftools, pefile, macholib). |
| `autoform --version` | fresh venv | PASSED | `autoform 0.0.1 (lean-toolchain leanprover/lean4:v4.30.0-rc1, joern 4.0.606)` |
| `autoform doctor` | fresh venv, run from `/tmp` | RAN, exit non-zero (required problems) | 4 of 6 required ok. `lean` and `lake` are installed on this host but at 4.36.0, not the pin 4.30.0-rc1 (MISMATCH). Joern 4.0.606, java, go, node, cc, clang, ld.lld, cargo found. `kotlinc` missing (optional). This is a host state, not a package defect. |
| `tests/test_package.py`, `tests/test_release_check.py` with `AUTOFORM_TEST_WHEEL` | pytest | PASSED, 36 passed, 0 skipped | Same files, same result on unmodified HEAD (no code change was made). |
| `lake build`, `audit_all.py --strict`, `Demo.lean` grep, `check_render.py`, `check_specs_fresh.py`, `check_docs.py`, `check_provenance.py` | releasing.md section 2 | NOT RUN | Need the pinned Lean 4.30.0-rc1 toolchain (host has 4.36.0) and generated modules and ledgers; outside this task. See T18/T19. |
| Gated suites (`AUTOFORM_TEST_JOERN`, `_LEAN`, `_ORACLES`, `_REQUIRE_LEAN`, `_INSTALLED_E2E`), `rust.yml` | releasing.md section 3 | NOT RUN | Need the real runtimes and pinned Lean; the E2E needs a Lean-pinned workspace. |
| Whole default suite | `pytest tests/` | NOT RUN | Excluded by the task. |
| CI workflow runs on the candidate commit | `release_check.sh` check 3 | CANNOT RUN HERE | Requires pushing the commit; `ci.yml` and `source.yml` have no run on this HEAD. |
| Tag, GitHub release, PyPI upload, SBOM, attestation | releasing.md sections 5 to 7 | NOT DONE, by design | Publishing steps; not performed. |

## Packaging defects found

None. No packaging file was changed, so no test was added.
