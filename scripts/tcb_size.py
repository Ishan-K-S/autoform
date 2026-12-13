#!/usr/bin/env python3
"""tcb_size.py -- lines of code per component of the trusted computing base.

`docs/trusted-base.md` names every component the guarantee relies on and what bounds it.
This prints how big each repository-resident component is, so "how much must I trust?"
has a number next to the table.

    python3 scripts/tcb_size.py            # table
    python3 scripts/tcb_size.py --json     # machine-readable

What the numbers are, and are not:

* Lines are physical lines (`wc -l` semantics on files that end in a newline), counted
  over the whole file, comments and docstrings included. Nothing is stripped, so a
  well-commented file is not made to look smaller than it is. A line count is a size, not
  a measure of risk.
* Every file is counted under exactly one component; TOTAL is the sum over distinct files.
* `cartographer/compiler/SourceCompiler.scala` is reported as it is, one row, however
  large. The embedded Python sidecar is a Python program inside a Scala string literal
  of that file; its row is informational (`embedded`) and is NOT added to the TOTAL,
  because those lines are already in the SourceCompiler row.
* External components (Lean's kernel, Joern, the language runtimes) are not in this
  repository, so their lines are not counted. Their row counts only the pin or driver
  files this repository keeps for them, and says what is outside.
* A path that does not exist is an error, never a silent zero.
"""

from __future__ import annotations

import argparse
import json
import os
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

SCALA = "cartographer/compiler/SourceCompiler.scala"
# The sidecar is the triple-quoted string assigned to this name in SourceCompiler.scala.
SIDECAR_OPEN = 'val pythonHandlerDecoder = """'

# Each component: id, human name, repository paths (files or directories, directories are
# walked for the suffixes in `suffixes`), optional `exclude` (repo-relative files already
# counted under another component), and `external` (what lives outside the repository).
COMPONENTS = [
    dict(
        id="lean-kernel",
        name="Lean kernel and toolchain (pins only)",
        paths=["lean-toolchain", "lake-manifest.json"],
        external="Lean 4 kernel, elaborator, lake, leanchecker (shipped with the toolchain)",
    ),
    dict(
        id="core-semantics",
        name="Core interpreter: Semantics.lean",
        paths=["Autoform/Lang/Core/Semantics.lean"],
    ),
    dict(
        id="core-support",
        name="Rest of Autoform/Lang/Core (syntax, numerics, stdlib)",
        paths=["Autoform/Lang/Core/"],
        exclude=["Autoform/Lang/Core/Semantics.lean"],
        suffixes=(".lean",),
    ),
    dict(
        id="renderer", name="Renderer: JSON AST to Lean term", paths=["cartographer/render_lean.py"]
    ),
    dict(
        id="lowering",
        name="Python lowering passes between exporter and renderer",
        paths=[
            "cartographer/ast_tools.py",
            "cartographer/generator_lowering.py",
            "cartographer/python_truth_lowering.py",
            "cartographer/python_truth_values.py",
            "cartographer/plain_class_values.py",
        ],
    ),
    dict(
        id="exporter",
        name="Exporter entry points and JSON/numeric encoders",
        paths=[
            "cartographer/export_ast.sc",
            "cartographer/prepare_cpg.sc",
            "cartographer/compiler/Json.scala",
            "cartographer/compiler/Numeric.scala",
        ],
    ),
    dict(id="source-compiler", name="SourceCompiler.scala (every lowering rule)", paths=[SCALA]),
    dict(
        id="python-sidecar",
        name="Embedded Python sidecar (inside SourceCompiler.scala)",
        paths=[SCALA],
        embedded=True,
    ),
    dict(
        id="joern",
        name="Joern front end (pin files only)",
        paths=["joern-version", "joern-sha512"],
        external="Joern (version pinned in joern-version) and the CPG it builds",
    ),
    dict(
        id="differential-oracle",
        name="Differential oracle and its verdict cache",
        paths=["scripts/differential.py", "scripts/oracle_cache.py"],
    ),
    dict(
        id="runtimes",
        name="Runtime drivers (CPython tracer is in the oracle)",
        paths=["scripts/runtime_backends.py", "scripts/native_c.py", "scripts/native_c_worker.py"],
        external="CPython, Node, JVM, Go, the C compiler as installed on the host",
    ),
    dict(
        id="sandbox",
        name="Confinement of the code under test",
        paths=["scripts/sandbox.py"],
        external="sandbox-exec, bwrap, unshare",
    ),
    dict(id="synth-specs", name="Specification synthesis", paths=["scripts/synth_specs.py"]),
    dict(id="mutate", name="Mutation gate", paths=["scripts/mutate.py"]),
    dict(
        id="audit",
        name="Axiom sweep, source sweep, kernel replay driver",
        paths=["scripts/audit_all.py", "Autoform/Harness/Audit.lean"],
    ),
    dict(id="guarantee", name="Guarantee publisher", paths=["scripts/guarantee.py"]),
    dict(id="sacm", name="Assurance-case roll-up", paths=["scripts/sacm.py"]),
]


def _count(path):
    with open(path, "rb") as f:
        return sum(1 for _ in f)


def _expand(root, comp):
    """The sorted repo-relative files of a component; FileNotFoundError if a path is absent."""
    out = []
    skip = set(comp.get("exclude", ()))
    for rel in comp["paths"]:
        full = os.path.join(root, rel)
        if rel.endswith("/"):
            if not os.path.isdir(full):
                raise FileNotFoundError(full)
            for here, dirs, names in os.walk(full):
                dirs.sort()
                for n in sorted(names):
                    if n.endswith(comp.get("suffixes") or ("",)):
                        out.append(os.path.relpath(os.path.join(here, n), root))
        elif os.path.isfile(full):
            out.append(rel)
        else:
            raise FileNotFoundError(full)
    return sorted(f for f in set(out) if f not in skip)


def sidecar_region(root):
    """(first, last) 1-based lines of the sidecar string literal in SourceCompiler.scala."""
    with open(os.path.join(root, SCALA), encoding="utf-8") as f:
        lines = f.read().splitlines()
    first = next((i for i, l in enumerate(lines, 1) if SIDECAR_OPEN in l), None)
    if first is None:
        raise ValueError(f"{SCALA}: no `{SIDECAR_OPEN}` found; update tcb_size.py")
    last = next(
        (i for i in range(first + 1, len(lines) + 1) if lines[i - 1].strip() == '"""'), None
    )
    if last is None:
        raise ValueError(f"{SCALA}: the sidecar string literal is not closed")
    return first, last


def measure(root=REPO):
    """([row...], total). A row: id, name, files, lines, external, embedded, region."""
    rows = []
    seen = {}
    for comp in COMPONENTS:
        row = dict(
            id=comp["id"],
            name=comp["name"],
            external=comp.get("external", ""),
            embedded=bool(comp.get("embedded")),
            region=None,
        )
        if row["embedded"]:
            first, last = sidecar_region(root)
            row.update(files=[], lines=last - first + 1, region=f"{SCALA}:{first}-{last}")
        else:
            files = _expand(root, comp)
            for f in files:
                if f in seen:
                    raise ValueError(f"{f} is counted under both {seen[f]} and {comp['id']}")
                seen[f] = comp["id"]
            row.update(files=files, lines=sum(_count(os.path.join(root, f)) for f in files))
        rows.append(row)
    total = sum(r["lines"] for r in rows if not r["embedded"])
    return rows, total


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--json", action="store_true", help="print JSON instead of a table")
    ap.add_argument("--root", default=REPO, help="repository root (default: this checkout)")
    args = ap.parse_args(argv)
    rows, total = measure(args.root)
    if args.json:
        json.dump({"total_lines": total, "components": rows}, sys.stdout, indent=2)
        print()
        return 0
    w = max(len(r["id"]) for r in rows)
    print(f"{'component':<{w}}  {'lines':>7}  files  notes")
    for r in rows:
        note = "embedded in source-compiler, not in TOTAL: " + r["region"] if r["embedded"] else ""
        if r["external"]:
            note = (note + "; " if note else "") + "outside the repo: " + r["external"]
        print(f"{r['id']:<{w}}  {r['lines']:>7}  {len(r['files']):>5}  {note}")
    print(
        f"{'TOTAL':<{w}}  {total:>7}  {sum(len(r['files']) for r in rows):>5}  "
        "distinct repository files; external components are not counted"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
