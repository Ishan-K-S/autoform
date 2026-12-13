"""docs/trusted-base.md names the trusted computing base; scripts/tcb_size.py sizes it.

These tests keep the document honest in the one way a test can: every repository path it
cites exists, every `path:line` citation points inside the file, every path the size
script counts is named in the document, and the size script's totals add up.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DOC = os.path.join(ROOT, "docs", "trusted-base.md")
SCRIPT = os.path.join(ROOT, "scripts", "tcb_size.py")

# A backticked token that names a repository file, optionally with `:line` or `:a-b`.
CITE = re.compile(
    r"`((?:[\w.\-]+/)*[\w.\-]+\.(?:py|lean|scala|sc|md|json|sh|yml|toml|tmpl))"
    r"(?::(\d+)(?:-(\d+))?)?`"
)
# Reports the pipeline writes; named in the document but not tracked files.
GENERATED = {
    "audit.json",
    "conformance.json",
    "mutation.json",
    "specs.json",
    "core-oracle.json",
    "guarantee.json",
    "export.log",
}
# Pin files have no extension.
BARE = ("joern-version", "joern-sha512", "lean-toolchain", "lake-manifest.json")


def _doc():
    with open(DOC, encoding="utf-8") as f:
        return f.read()


def _tcb():
    import importlib.util

    spec = importlib.util.spec_from_file_location("af_tcb_size", SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _nlines(path):
    with open(path, "rb") as f:
        return sum(1 for _ in f)


def test_the_document_cites_files_that_exist_and_lines_inside_them():
    cites = CITE.findall(_doc())
    assert len(cites) > 40, "the document should cite its evidence"
    for rel, start, end in cites:
        if "/" not in rel and rel in GENERATED:
            assert not start, rel
            continue
        path = os.path.join(ROOT, rel)
        assert os.path.isfile(path), f"docs/trusted-base.md cites a missing file: {rel}"
        for n in (start, end):
            if n:
                assert 1 <= int(n) <= _nlines(path), f"{rel}:{n} is past the end of the file"
        if start and end:
            assert int(start) <= int(end), f"{rel}:{start}-{end} is a backwards range"


def test_the_pin_files_exist():
    for name in BARE:
        assert os.path.isfile(os.path.join(ROOT, name)), name
        assert f"`{name}`" in _doc(), name


def test_every_counted_path_is_named_in_the_document_and_exists():
    tcb = _tcb()
    doc = _doc()
    for comp in tcb.COMPONENTS:
        assert f"`{comp['id']}`" in doc, f"component id {comp['id']} is not in the table"
        for rel in comp["paths"]:
            assert os.path.exists(os.path.join(ROOT, rel)), rel
            assert f"`{rel}`" in doc or f"`{rel.rstrip('/')}/`" in doc, (
                f"{rel} is counted by tcb_size.py but not named in docs/trusted-base.md"
            )


def test_every_script_or_source_the_named_components_rely_on_is_listed():
    """The components the task names must each be a row."""
    ids = {c["id"] for c in _tcb().COMPONENTS}
    for want in (
        "lean-kernel",
        "core-semantics",
        "renderer",
        "exporter",
        "source-compiler",
        "python-sidecar",
        "joern",
        "differential-oracle",
        "runtimes",
        "sandbox",
        "synth-specs",
        "mutate",
        "audit",
        "guarantee",
        "sacm",
    ):
        assert want in ids, want


def test_files_are_counted_once_and_totals_add_up():
    tcb = _tcb()
    rows, total = tcb.measure(ROOT)
    files = []
    for row in rows:
        files.extend(row["files"])
        if row["embedded"]:
            continue
        assert row["lines"] == sum(_nlines(os.path.join(ROOT, f)) for f in row["files"]), row["id"]
    assert len(files) == len(set(files)), "a file is counted under two components"
    assert total == sum(r["lines"] for r in rows if not r.get("embedded"))
    assert total == sum(_nlines(os.path.join(ROOT, f)) for f in set(files))


def test_the_compiler_is_reported_as_is_and_the_sidecar_is_inside_it():
    tcb = _tcb()
    rows = {r["id"]: r for r in tcb.measure(ROOT)[0]}
    scala = "cartographer/compiler/SourceCompiler.scala"
    assert rows["source-compiler"]["files"] == [scala]
    assert rows["source-compiler"]["lines"] == _nlines(os.path.join(ROOT, scala))
    side = rows["python-sidecar"]
    assert side["embedded"] is True
    assert 0 < side["lines"] < rows["source-compiler"]["lines"]


def test_external_components_say_what_is_outside_the_repository():
    rows = {r["id"]: r for r in _tcb().measure(ROOT)[0]}
    for ident in ("lean-kernel", "joern", "runtimes", "sandbox"):
        assert rows[ident]["external"], ident


def test_a_missing_path_is_an_error_not_a_zero(tmp_path):
    tcb = _tcb()
    with pytest.raises(FileNotFoundError):
        tcb.measure(str(tmp_path))


def test_the_script_runs_and_prints_the_total():
    out = subprocess.run([sys.executable, SCRIPT], capture_output=True, text=True, cwd="/")
    assert out.returncode == 0, out.stderr
    rows, total = _tcb().measure(ROOT)
    assert re.search(rf"^TOTAL\s+{total}\b", out.stdout, re.M), out.stdout
    for r in rows:
        assert r["id"] in out.stdout


def test_json_output_agrees_with_the_table():
    out = subprocess.run(
        [sys.executable, SCRIPT, "--json"], capture_output=True, text=True, cwd="/"
    )
    assert out.returncode == 0, out.stderr
    data = json.loads(out.stdout)
    rows, total = _tcb().measure(ROOT)
    assert data["total_lines"] == total
    assert {r["id"]: r["lines"] for r in data["components"]} == {r["id"]: r["lines"] for r in rows}
