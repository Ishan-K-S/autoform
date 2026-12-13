"""Smoke test for the manual and gate scripts catalogued in docs/tools.md.

Each Python tool must (a) answer `--help` with exit 0 and a usage line, or, where it has
no argparse front end, (b) import without side effects. None needs Lean or Joern.
Tools run in a subprocess with cwd set to a scratch directory so a script cannot touch
the repo, and the registry itself is checked for an entry per tool.
"""

from __future__ import annotations

import importlib.util
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
SCRIPTS = ROOT / "scripts"

HELP_TOOLS = [
    "fvspec",
    "extract_sample_ast",
    "external_callees",
    "scale_test",
    "check_render",
    "check_specs_fresh",
    "check_docs",
    "check_provenance",
]
# No --help: label_function_counts treats argv[1] as a path, strip_kernel_attrs as a dir.
IMPORT_ONLY_TOOLS = ["label_function_counts", "strip_kernel_attrs"]
REGISTERED = [
    "fvspec.py",
    "extract_sample_ast.py",
    "label_function_counts.py",
    "strip_kernel_attrs.py",
    "external_callees.py",
    "scale_test.py",
    "arity_blast.lean.tmpl",
    "kernel_shim/include/linux/math64.h",
    "release_check.sh",
    "check_render.py",
    "check_specs_fresh.py",
    "check_docs.py",
    "check_provenance.py",
]


@pytest.mark.parametrize("name", HELP_TOOLS)
def test_help_exits_cleanly(name, tmp_path):
    r = subprocess.run(
        [sys.executable, str(SCRIPTS / f"{name}.py"), "--help"],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 0, r.stderr
    assert "usage:" in r.stdout.lower()


@pytest.mark.parametrize("name", IMPORT_ONLY_TOOLS)
def test_import_has_no_side_effects(name, tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    monkeypatch.syspath_prepend(str(SCRIPTS))  # sibling imports such as deep_json
    spec = importlib.util.spec_from_file_location(f"_smoke_{name}", SCRIPTS / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)  # run_name is not __main__, so main() does not run
    assert callable(mod.main)
    assert list(tmp_path.iterdir()) == []


def test_strip_kernel_attrs_rejects_bad_usage(tmp_path):
    r = subprocess.run(
        [sys.executable, str(SCRIPTS / "strip_kernel_attrs.py")],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r.returncode == 2


@pytest.mark.parametrize("rel", REGISTERED)
def test_registry_lists_tool(rel):
    assert (SCRIPTS / rel).exists(), rel
    text = (ROOT / "docs" / "tools.md").read_text()
    assert f"`{rel}`" in text, f"docs/tools.md has no backticked entry for {rel}"
