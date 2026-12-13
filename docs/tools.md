# tools

Registry of the scripts under `scripts/` that are run by hand or by a named CI gate, not
by `autoform` itself. Each entry says what it is for, how to run it, what it reads and
writes, and whether CI runs it. "CI" means the workflows in `.github/workflows/`.
`tests/test_tools_smoke.py` checks that every Python tool here answers `--help` (or
imports cleanly) without Lean or Joern, and that each name below stays listed.

CI facts were read from `.github/workflows/*.yml`. `pytest tests/` runs in `ci.yml:338-342`
and `machine.yml:57`; where an entry says "tests only" the script is exercised by a unit
test, not run as a step.

## Manual tools

### `fvspec.py`
- Purpose: the anti-vacuity gate over the FVSpec benchmark (9,415 Lean challenges); see
  `docs/fvspec.md` (`scripts/fvspec.py:1-20`).
- Run: `python3 scripts/fvspec.py --path <fvspec checkout> [--limit N] [--out FILE] [--cache DIR] [--canonical-only] [--per-theorem] [--quiet]`.
- Inputs/outputs: reads a FVSpec checkout; writes a JSON report to `--out`.
- CI: no. No workflow references it; the smoke test checks `--help` only.

### `extract_sample_ast.py`
- Purpose: cut a sample corpus (`ast-V8BaseSample.json`, `ast-LinuxLibSample.json`) out of a
  larger parent AST, deterministically, by function name, so samples carry provenance
  (`scripts/extract_sample_ast.py:1-25`).
- Run: `python3 scripts/extract_sample_ast.py PARENT.json (--names NAME... | --from-lean FILE) --out OUT [--verify FILE]`.
- Inputs/outputs: parent AST in, sample AST out; `--verify` compares against an existing file.
- CI: no (referenced from `provenance/ast-V8BaseSample.json.prov.json` as the exporter).

### `label_function_counts.py`
- Purpose: for each hole label, how many functions become fully hole-free if only that
  label is fixed (`onlyFunctions`), to rank the next fix.
- Run: `python3 scripts/label_function_counts.py ast-<Module>.json [--merge-into ledger.json]`.
  It has no `--help`; with no argument it prints its docstring and exits 1.
- Inputs/outputs: reads an AST; prints a table; `--merge-into` rewrites the given ledger
  JSON with a `holesByLabelOnlyFunctionCount` key.
- CI: no.

### `strip_kernel_attrs.py`
- Purpose: remove GCC/kernel attributes (`__init`, `__user`, `__printf(..)` and similar) that
  make Joern's preprocessor-free C parser drop whole functions.
- Run: `python3 scripts/strip_kernel_attrs.py DIR`. No `--help`: any argument other than a
  directory exits 2.
- Inputs/outputs: **rewrites every `*.c` and `*.h` under DIR in place**. Run it on a staging
  copy only.
- CI: no.

### `external_callees.py`
- Purpose: rank the calls that leave the translated program, mirroring `Ctx.resolvable`,
  to choose which library call to model or contract next (`docs/contracts.md`).
- Run: `python3 scripts/external_callees.py ast-A.json ast-B.json ... [--json OUT] [--top N]`.
- Inputs/outputs: reads ASTs (and the Lean sources for the modelled-builtin list); prints a
  table, optionally writes JSON.
- CI: tests only (`tests/test_external_callees.py`).

### `scale_test.py`
- Purpose: run the pipeline stage by stage on an arbitrary source tree, recording time, peak
  RSS, artifact sizes and hole counts per stage (`docs/scale.md`).
- Run: `python3 scripts/scale_test.py --target NAME SRC [--scratch DIR] [--out FILE] [--keep] [--recursion-limit N] [--max-rec-depth N] [--report FILE]`.
- Inputs/outputs: needs Joern and Lean for a real run; writes `Autoform/Generated/<Module>.lean`
  (removed again unless `--keep`) and results JSON to `--out`.
- CI: no. Only `--help` is exercised here.

### `arity_blast.lean.tmpl`
- Purpose: a Lean template that counts, per rendered corpus, the free-call sites passing more
  positional arguments than the resolved callee accepts, i.e. the sites `posRejected` newly
  rejects (`scripts/arity_blast.lean.tmpl:1-12`). Added in `d82d0eb` (2026-08-20), whose
  message reports the measured counts; the write-up is STRATEGY.md section "The blast
  radius of making surplus positional arguments raise, measured" (line 2075).
- Run: `sed 's/@MODULE@/LinuxLib/g' scripts/arity_blast.lean.tmpl > /tmp/A.lean && lake env lean /tmp/A.lean`.
- Inputs/outputs: imports `Autoform.Generated.<Module>` and `Autoform.Ledger`; prints counts and
  exemplars through `#eval`.
- CI: no. Nothing else uses it: no script, test, workflow or `lakefile.toml` entry names it
  (grep over the tree). It is a one-off measurement kept for re-running by hand. Not
  runnable on a machine without Lean, so not verified here.

### `kernel_shim/include/linux/math64.h`
- Purpose: a stand-in for the kernel header `<linux/math64.h>`. The file is two lines that
  `#include <autoform_kernel_shim.h>` (`scripts/kernel_shim/include/linux/math64.h:1-2`),
  which declares the integer types and helpers (for example `div_u64_rem`,
  `mul_u64_u64_div_u64`) in `scripts/kernel_shim/include/autoform_kernel_shim.h`. The other
  nine headers in `include/linux/` are identical two-line forwarders. Added in `c9831c2`
  (2026-09-26) with the rest of the shim.
- Run: not run directly. `scripts/machine_regress.py` passes `-isystem scripts/kernel_shim/include`
  (`machine_regress.py:54,107,135`), so a kernel source's `#include <linux/math64.h>` resolves here.
- Inputs/outputs: header only; no outputs.
- CI: indirectly, through `machine.yml` (which runs `pytest tests`, including
  `tests/test_machine_regress_faults.py`). Whether a given source actually includes
  `<linux/math64.h>` is not established by anything here: no file in the tree other than
  the shim names it.

## Release and integrity gates

### `release_check.sh`
- Purpose: preconditions for cutting a release: clean tree, one version across
  `pyproject.toml`, `src/autoform/__init__.py`, `lakefile.toml` and `CHANGELOG.md`, required
  workflows green on this HEAD, version not on PyPI. It never tags or uploads
  (`scripts/release_check.sh:1-14`).
- Run: `scripts/release_check.sh [--repo OWNER/REPO]`. Needs `git`, `gh`, `curl`, `python3` and network.
- Outputs: ok/FAIL lines; exit 0, 1 (a check failed) or 2 (a tool or lookup failed).
- CI: no; run by hand before a release (`docs/releasing.md`). Tests only (`tests/test_release_check.py`).

### `check_render.py`
- Purpose: re-render every tracked AST and confirm the result still matches what was measured
  (`docs/integrity.md`).
- Run: `python3 scripts/check_render.py [--typecheck] [--record] [modules ...]`.
- Outputs: exit 2 when it had nothing to compare (`ci.yml:194-196`).
- CI: yes (`ci.yml:215-216`; a non-gating report run at `ci.yml:463-466`).

### `check_specs_fresh.py`
- Purpose: bind each spec module to the hashes of the corpus it was generated from, so a
  changed corpus invalidates its specs loudly.
- Run: `python3 scripts/check_specs_fresh.py [--record] [--corpus MODULE]`.
- Inputs/outputs: reads `artifact-manifest.json`; `--record` rewrites its pins.
- CI: yes (`ci.yml:229-230`).

### `check_docs.py`
- Purpose: check that figures quoted in the docs match the artifacts they cite.
- Run: `python3 scripts/check_docs.py [--root DIR]`. Exit 0 current, 1 stale, 2 artifact missing.
- CI: yes (`ci.yml:331-332`).

### `check_provenance.py`
- Purpose: every tracked `ast-*.json` has a provenance record or is named in the
  unattributed baseline; runs without Joern.
- Run: `python3 scripts/check_provenance.py [--root DIR] [--strict] [--verify-source] [--artifact FILE]`.
- CI: yes (`ci.yml:249-250`).
