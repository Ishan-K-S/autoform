"""scripts/tidy.py: behaviour-preserving cleanup. Every rewrite must keep the syntax tree."""

from __future__ import annotations

import ast
import importlib.util
import subprocess
import sys
from pathlib import Path

import pytest

SCRIPT = Path(__file__).resolve().parent.parent / "scripts" / "tidy.py"
spec = importlib.util.spec_from_file_location("tidy", SCRIPT)
tidy = importlib.util.module_from_spec(spec)
sys.modules["tidy"] = tidy
spec.loader.exec_module(tidy)


def make_repo(tmp_path: Path, files: dict[str, str]) -> Path:
    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    for name, text in files.items():
        p = tmp_path / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(text.encode())
    subprocess.run(["git", "-C", str(tmp_path), "add", "-A"], check=True)
    return tmp_path


def test_trailing_whitespace_and_eof_fixed_in_python(tmp_path):
    repo = make_repo(tmp_path, {"a.py": "x = 1   \ny = 2\t\n\n\n"})
    changed, _ = tidy.run(repo, apply=True, fmt=False)
    assert [p.name for p in changed] == ["a.py"]
    assert (repo / "a.py").read_text() == "x = 1\ny = 2\n"


def test_whitespace_inside_a_string_literal_is_preserved(tmp_path):
    src = 'DOC = """keep this   \nand this\t\n"""   \nz = 1\n'
    repo = make_repo(tmp_path, {"a.py": src})
    tidy.run(repo, apply=True, fmt=False)
    new = (repo / "a.py").read_text()
    assert ast.dump(ast.parse(new)) == ast.dump(ast.parse(src))
    assert "keep this   \n" in new and "and this\t\n" in new
    assert new.endswith('"""\nz = 1\n')


def test_file_that_does_not_parse_is_left_alone(tmp_path):
    src = "def broken(:   \n"
    repo = make_repo(tmp_path, {"a.py": src})
    changed, notes = tidy.run(repo, apply=True, fmt=False)
    assert changed == [] and (repo / "a.py").read_text() == src
    assert any("does not parse" in n for n in notes)


def test_report_mode_does_not_write_and_returns_one(tmp_path, capsys):
    repo = make_repo(tmp_path, {"a.py": "x = 1  \n"})
    assert tidy.main(["--root", str(repo)]) == 1
    assert (repo / "a.py").read_text() == "x = 1  \n"
    assert tidy.main(["--root", str(repo), "--apply"]) == 0
    assert tidy.main(["--root", str(repo)]) == 0


@pytest.mark.parametrize(
    "name",
    [
        "Autoform/X.lean",
        "tests/fixtures/f.py",
        "examples/e.py",
        "artifacts/a.py",
        "provenance/p.json",
        "licenses/L.txt",
        "data.json",
    ],
)
def test_protected_and_unknown_files_are_never_touched(tmp_path, name):
    src = "x = 1   \n"
    repo = make_repo(tmp_path, {name: src})
    tidy.run(repo, apply=True, fmt=False)
    assert (repo / name).read_text() == src


@pytest.mark.parametrize("name", ["a.md", "a.sh", "a.yml", "a.toml"])
def test_non_python_files_only_get_their_final_newline(tmp_path, name):
    repo = make_repo(tmp_path, {name: "a: |\n  keep  \n\n\n"})
    tidy.run(repo, apply=True, fmt=False)
    assert (repo / name).read_text() == "a: |\n  keep  \n"


def test_idempotent(tmp_path):
    repo = make_repo(tmp_path, {"a.py": "x = 1  \n\n\n", "b.md": "t\n\n"})
    tidy.run(repo, apply=True, fmt=False)
    changed, _ = tidy.run(repo, apply=True, fmt=False)
    assert changed == []


def test_crlf_python_is_normalised_and_still_parses(tmp_path):
    repo = make_repo(tmp_path, {"a.py": "x = 1  \r\ny = 2\r\n"})
    tidy.run(repo, apply=True, fmt=False)
    assert (repo / "a.py").read_bytes() == b"x = 1\ny = 2\n"


def test_format_step_changes_only_format_paths_and_keeps_the_tree(tmp_path):
    pytest.importorskip("ruff", reason="ruff is only needed for --format")
    ugly = "def f( a,b ):\n    return {  'k':a,'v':b }\n"
    repo = make_repo(tmp_path, {"src/m.py": ugly, "other/s.py": ugly})
    tidy.run(repo, apply=True, fmt=True)
    assert (repo / "other" / "s.py").read_text() == ugly
    new = (repo / "src" / "m.py").read_text()
    assert new != ugly and ast.dump(ast.parse(new)) == ast.dump(ast.parse(ugly))


def test_file_named_in_a_provenance_record_is_never_touched(tmp_path):
    ugly = "def f( a,b ):   \n    return a\n"
    repo = make_repo(tmp_path, {
        "scripts/bound.py": ugly, "scripts/free.py": ugly,
        "provenance/x.prov.json": '{"exporter_sources": ["scripts/bound.py"]}',
    })
    tidy.run(repo, apply=True, fmt=True)
    assert (repo / "scripts" / "bound.py").read_text() == ugly
    assert (repo / "scripts" / "free.py").read_text() != ugly


def test_the_real_tree_is_idempotent_under_hygiene():
    """Running the hygiene pass on this checkout must be a no-op once it has been applied."""
    root = SCRIPT.parent.parent
    changed, _ = tidy.run(root, apply=False, fmt=False)
    assert changed == [], "run `python scripts/tidy.py --apply` and commit the result"
